#!/usr/bin/env python3
"""TSS plánovač organických príspevkov pre FB a IG cez Meta Graph API.

FB: natívne naplánovanie v Mete. IG (a voliteľné príbehy): fronta v súkromnom GitHub
repe, ktorú zverejňuje GitHub Actions (ten istý skript, príkaz `zverejni-splatne`).

Len štandardná knižnica Pythonu + macOS `sips` (prevod PNG -> JPEG pre IG).
Návod: 06_planovac/NASTAVENIE.md. Prehľad príkazov: python3 planovac.py --help

Bezpečnosť:
  * predvolene sa NIČ neodosiela (dry-run), odoslanie len s --odoslat + potvrdením,
  * tokeny sa čítajú len z ~/.config/tss-planovac/ (Mac) alebo z GitHub secretu META_TOKEN (Actions),
  * nikdy sa nič nepropaguje (žiadne volania reklamného API).
"""
import argparse
import base64
import csv
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from datetime import datetime, timedelta, timezone
from pathlib import Path
from zoneinfo import ZoneInfo

TU = Path(__file__).resolve().parent
PROFILY_SUBOR = TU / "profily.json"
LOG_DISK = TU / "log" / "udalosti.jsonl"          # na Google Disku
KONFIG = Path.home() / ".config" / "tss-planovac"  # tokeny, mimo Disku
WORKFLOW_CESTA = ".github/workflows/zverejni.yml"

FB_MIN_PREDSTIH = timedelta(minutes=10)   # Meta: 10 min až 30 dní
FB_MAX_PREDSTIH = timedelta(days=30)
IG_MIN_PREDSTIH = timedelta(minutes=20)   # rezerva na push + oneskorenie cronu
MAX_MESKANIE = timedelta(hours=6)         # IG: neskôr ako 6 h po čase sa nezverejní, len upozorní
MAX_POKUSOV = 4
STLPCE = ["id", "datum_cas", "asset", "jazyk", "obrazky", "text", "pribeh", "preskocit", "poznamka"]
ZNACKY = ["pandora", "keetec", "gswf", "nasiol"]
GITHUB_PREDVOLENE = {"repo": None, "vetva": "main", "rezim": "okno", "okno_utc": [5, 19]}
# rezim "okno"  = verejné repo: cron každých 15 min v okne okno_utc (minúty zadarmo)
# rezim "presne" = súkromné repo: cron len v časoch príspevkov + 30 a 90 min (šetrí 2000 min/mes.)
PRESNE_POSUNY_MIN = (2, 32, 92)

# --- kontroly textu (CLAUDE.md pravidlá 1, 2, 9, 10) ---
RE_CENY = re.compile(
    r"(€|\$|£|\bEUR\b|\bKč\b|\bCZK\b|\bHUF\b|\d\s*Ft\b|\d\s*,-|\bcen[auyě]?\b|\bcenou\b|\bcien\b|\bcenov\w*"
    r"|\bzľav\w*|\bzlav\w*|\bslev\w*|\bprice\w*|\bpreis\w*|\brabatt\w*|\bdiscount\w*|\bkedvezm\w*"
    r"|\bár\b|\bárak\b|\báron\b|\bárú\b)", re.I)
RE_PROMO = re.compile(r"(\bakci[aeiíy]\b|\bakce\b|\bzadarmo\b|\bzdarma\b|\bgratis\b|\bkostenlos\b|\bsale\b|%)", re.I)
RE_ODKAZ = re.compile(r"(https?://|www\.|tssgroup|\b[\w-]+\.(?:sk|cz|eu|com|hu|at|de|net|shop)\b)", re.I)
ZNAKY_SK = set("ľĺŕôä")
ZNAKY_CZ = set("ěřůĚŘŮ")
ZNAKY_SKCZ = set("čďěĺľňôŕřšťůýžČĎĚĽŇŘŠŤŮÝŽ")  # bez á é í ó ú ä (sú aj v HU/DE)
ZNAKY_HU = set("őűŐŰ")

TZ = None
API_VERZIA = "v27.0"


# ======================================================================= pomocné

PROFILY_AKTUALNE = {}  # naplní nacitaj_profily (aj v GitHub Actions z kópie profily.json v repe)


def nacitaj_profily(subor=PROFILY_SUBOR):
    global TZ, API_VERZIA
    data = json.loads(Path(subor).read_text(encoding="utf-8"))
    TZ = ZoneInfo(data.get("casova_zona", "Europe/Bratislava"))
    API_VERZIA = data.get("api_verzia", API_VERZIA)
    data["github"] = {**GITHUB_PREDVOLENE, **(data.get("github") or {})}
    PROFILY_AKTUALNE.clear(); PROFILY_AKTUALNE.update(data.get("profily") or {})
    return data


def uloz_profily(data):
    PROFILY_SUBOR.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def teraz():
    return datetime.now(TZ)


def parse_cas(s):
    return datetime.strptime(s.strip(), "%Y-%m-%d %H:%M").replace(tzinfo=TZ)


def skrat(s, n):
    s = " ".join(s.split())
    return s if len(s) <= n else s[: n - 1] + "…"


def nova_udalost(udalost):
    return {"udalost_id": uuid.uuid4().hex, "cas": teraz().isoformat(timespec="seconds"), **udalost}


def log_udalost(udalost, subor=LOG_DISK):
    udalost = nova_udalost(udalost)
    subor.parent.mkdir(parents=True, exist_ok=True)
    with open(subor, "a", encoding="utf-8") as f:
        f.write(json.dumps(udalost, ensure_ascii=False) + "\n")
    return udalost


def citaj_jsonl_text(text):
    out = []
    for riadok in (text or "").splitlines():
        if riadok.strip():
            try:
                out.append(json.loads(riadok))
            except json.JSONDecodeError:
                pass
    return out


def citaj_jsonl(p):
    return citaj_jsonl_text(p.read_text(encoding="utf-8")) if p.exists() else []


def synchronizuj_log(gh):
    """Udalosti z GitHub Actions (log/udalosti.jsonl v repe) prenesie do 06_planovac/log/udalosti.jsonl."""
    if not gh:
        return
    obsah = gh.subor("log/udalosti.jsonl")
    if not obsah:
        return
    disk_ids = {u.get("udalost_id") for u in citaj_jsonl(LOG_DISK)}
    nove = [u for u in citaj_jsonl_text(obsah.decode("utf-8")) if u.get("udalost_id") not in disk_ids]
    if nove:
        LOG_DISK.parent.mkdir(parents=True, exist_ok=True)
        with open(LOG_DISK, "a", encoding="utf-8") as f:
            for u in sorted(nove, key=lambda u: u.get("cas", "")):
                f.write(json.dumps(u, ensure_ascii=False) + "\n")


def aktivne_zaznamy():
    """(id, asset, kanal) -> posledná udalosť, ak nie je zrušená/zlyhaná."""
    posledne = {}
    for u in sorted(citaj_jsonl(LOG_DISK), key=lambda u: u.get("cas", "")):
        if "id" in u and "kanal" in u:
            posledne[(u["id"], u.get("asset"), u["kanal"])] = u
    return {k: u for k, u in posledne.items() if u.get("stav") in ("naplanovane", "vo_fronte", "zverejnene")}


def rozmery_obrazka(p):
    """(šírka, výška) z hlavičky PNG/JPEG, inak None."""
    with open(p, "rb") as f:
        hlav = f.read(26)
        if hlav[:8] == b"\x89PNG\r\n\x1a\n":
            return int.from_bytes(hlav[16:20], "big"), int.from_bytes(hlav[20:24], "big")
        if hlav[:2] == b"\xff\xd8":
            f.seek(2)
            while True:
                b = f.read(1)
                while b and b != b"\xff":
                    b = f.read(1)
                while b == b"\xff":
                    b = f.read(1)
                if not b:
                    return None
                if b[0] in (0xC0, 0xC1, 0xC2):
                    f.read(3)
                    h = int.from_bytes(f.read(2), "big")
                    w = int.from_bytes(f.read(2), "big")
                    return w, h
                f.seek(int.from_bytes(f.read(2), "big") - 2, 1)
    return None


def jpeg_bajty(zdroj):
    """PNG -> JPEG (macOS sips) a vráti bajty. Dočasný súbor sa hneď zmaže."""
    if zdroj.suffix.lower() in (".jpg", ".jpeg"):
        return zdroj.read_bytes()
    with tempfile.TemporaryDirectory() as tmp:
        ciel = Path(tmp) / "obr.jpg"
        r = subprocess.run(["sips", "-s", "format", "jpeg", "-s", "formatOptions", "92", str(zdroj), "--out", str(ciel)],
                           capture_output=True, text=True)
        if r.returncode != 0 or not ciel.exists():
            raise RuntimeError(f"Prevod na JPEG zlyhal: {zdroj.name}: {r.stderr.strip()}")
        return ciel.read_bytes()


def pribeh_bajty(zdroj):
    """Príbeh 1080×1920 (9:16): príspevok celý v strede, pozadie = ten istý obrázok rozmazaný a stmavený. (7. 12. 2026)"""
    with tempfile.TemporaryDirectory() as tmp:
        ciel = Path(tmp) / "pribeh.jpg"
        filt = ("[0:v]scale=1080:1920:force_original_aspect_ratio=increase,crop=1080:1920,boxblur=40:3,"
                "eq=brightness=-0.22[bg];[0:v]scale=1080:-2[fg];[bg][fg]overlay=(W-w)/2:(H-h)/2")
        r = subprocess.run(["ffmpeg", "-nostdin", "-v", "error", "-y", "-i", str(zdroj), "-filter_complex", filt,
                            "-frames:v", "1", "-q:v", "2", str(ciel)], capture_output=True, text=True)
        if r.returncode != 0 or not ciel.exists():
            raise RuntimeError(f"Príbeh 9:16 zlyhal: {zdroj.name}: {r.stderr.strip()[:200]}")
        return ciel.read_bytes()


def je_video(p):
    return Path(p).suffix.lower() == ".mp4"


def kontrola_videa(p):
    """Reel (jedno .mp4): 9:16, 3–60 s (limit príbehu), H.264 + AAC. Vráti zoznam chýb."""
    r = subprocess.run(["ffprobe", "-v", "error", "-show_entries", "stream=codec_type,codec_name,width,height",
                        "-show_entries", "format=duration", "-of", "json", str(p)], capture_output=True, text=True)
    if r.returncode != 0:
        return [f"{p.name}: video sa nedá prečítať"]
    d = json.loads(r.stdout)
    chyby = []
    v = next((x for x in d.get("streams", []) if x.get("codec_type") == "video"), None)
    a = next((x for x in d.get("streams", []) if x.get("codec_type") == "audio"), None)
    if not v or v["codec_name"] != "h264" or (a and a["codec_name"] != "aac"):
        chyby.append(f"{p.name}: video musí byť H.264 so zvukom AAC")
    if v and (abs(v["width"] / v["height"] - 9 / 16) > 0.01 or v["width"] < 540):
        chyby.append(f"{p.name}: {v['width']}×{v['height']}, reel musí byť 9:16 a aspoň 540×960")
    if not 3 <= float(d["format"]["duration"]) <= 60:
        chyby.append(f"{p.name}: dĺžka musí byť 3 až 60 s (príbeh)")
    if p.stat().st_size > 70 * 1024 * 1024:
        chyby.append(f"{p.name} > 70 MB")
    return chyby


# ======================================================================= Meta Graph API

class ApiChyba(Exception):
    pass


def token_zo_suboru(meno):
    p = KONFIG / meno
    if not p.exists():
        raise SystemExit(f"Chýba token {p}. Pozri 06_planovac/NASTAVENIE.md.")
    if p.stat().st_mode & 0o077:
        print(f"⚠️  {p} má príliš voľné práva, spusti: chmod 600 \"{p}\"")
    t = p.read_text().strip()
    if not t:
        raise SystemExit(f"Súbor {p} je prázdny.")
    return t


def _multipart(polia, subory):
    """subory: {pole: (meno_suboru, bajty)}"""
    hranica = uuid.uuid4().hex
    telo = bytearray()
    for k, v in polia.items():
        telo += f"--{hranica}\r\nContent-Disposition: form-data; name=\"{k}\"\r\n\r\n{v}\r\n".encode()
    for k, (meno, bajty) in subory.items():
        typ = "image/png" if meno.lower().endswith(".png") else "image/jpeg"
        telo += (f"--{hranica}\r\nContent-Disposition: form-data; name=\"{k}\"; filename=\"{meno}\"\r\n"
                 f"Content-Type: {typ}\r\n\r\n").encode()
        telo += bajty + b"\r\n"
    telo += f"--{hranica}--\r\n".encode()
    return bytes(telo), f"multipart/form-data; boundary={hranica}"


def api(metoda, cesta, token, parametre=None, subory=None):
    parametre = dict(parametre or {})
    parametre["access_token"] = token
    url = f"https://graph.facebook.com/{API_VERZIA}/{cesta.lstrip('/')}"
    data, hlavicky = None, {}
    if metoda in ("GET", "DELETE"):
        url += "?" + urllib.parse.urlencode(parametre)
    elif subory:
        data, ct = _multipart(parametre, subory)
        hlavicky["Content-Type"] = ct
    else:
        data = urllib.parse.urlencode(parametre).encode()
        hlavicky["Content-Type"] = "application/x-www-form-urlencoded"
    for pokus in range(3):
        req = urllib.request.Request(url, data=data, method=metoda, headers=hlavicky)
        try:
            with urllib.request.urlopen(req, timeout=120) as r:
                return json.loads(r.read().decode() or "{}")
        except urllib.error.HTTPError as e:
            try:
                err = json.loads(e.read().decode()).get("error", {})
            except Exception:
                err = {}
            if e.code >= 500 and pokus < 2:
                time.sleep(3 * (pokus + 1))
                continue
            sprava = err.get("error_user_msg") or err.get("message") or f"HTTP {e.code}"
            raise ApiChyba(f"{sprava} (kód {err.get('code')}/{err.get('error_subcode')}, {metoda} {cesta.split('?')[0]})")
        except urllib.error.URLError as e:
            if pokus < 2:
                time.sleep(5)
                continue
            raise ApiChyba(f"Sieť nedostupná: {e.reason}")


def nahraj_video(url, token, bajty):
    """Nahrá celé video na adresu, ktorú vrátila Meta (rupload)."""
    if not url.startswith("https://rupload.facebook.com/"):
        raise ApiChyba("Neočakávaná adresa na nahratie videa")
    req = urllib.request.Request(url, data=bajty, method="POST", headers={
        "Authorization": f"OAuth {token}", "offset": "0", "file_size": str(len(bajty)),
        "Content-Type": "application/octet-stream"})
    try:
        with urllib.request.urlopen(req, timeout=180) as r:
            if not json.loads(r.read().decode() or "{}").get("success"):
                raise ApiChyba("Nahratie videa Meta nepotvrdila")
    except urllib.error.HTTPError as e:
        raise ApiChyba(f"Nahratie videa zlyhalo: HTTP {e.code} {e.read().decode(errors='replace')[:200]}")
    except urllib.error.URLError as e:
        raise ApiChyba(f"Nahratie videa zlyhalo: {e.reason}")


def fb_video(page, ptok, druh, bajty, par=None):
    """druh: video_reels | video_stories. Vráti (video_id, odpoveď finish)."""
    st = api("POST", f"{page}/{druh}", ptok, {"upload_phase": "start"})
    nahraj_video(st["upload_url"], ptok, bajty)
    return st["video_id"], api("POST", f"{page}/{druh}", ptok,
                               {"upload_phase": "finish", "video_id": st["video_id"], **(par or {})})


class Tokeny:
    def __init__(self):
        self._system = None
        self._stranky = {}

    @property
    def system(self):
        if self._system is None:
            self._system = os.environ.get("META_TOKEN", "").strip() or token_zo_suboru("token")
        return self._system

    def stranka(self, page_id):
        if page_id not in self._stranky:
            r = api("GET", page_id, self.system, {"fields": "access_token,name"})
            if "access_token" not in r:
                raise ApiChyba(f"Systémový používateľ nemá prístup k stránke {page_id} (chýba access_token).")
            self._stranky[page_id] = r["access_token"]
        return self._stranky[page_id]

    def ig(self, polozka):
        """IG cez Facebook Login: token stránky prepojenej s IG, inak systémový token (keetec_czsk)."""
        return self.stranka(polozka["fb_page_id"]) if polozka.get("fb_page_id") else self.system


# ======================================================================= GitHub (fronta IG)

class GhChyba(Exception):
    def __init__(self, sprava, kod=None):
        super().__init__(sprava)
        self.kod = kod


class GitHub:
    """Fronta v súkromnom repe cez GitHub REST API (bez gitu a bez klonu na Macu)."""

    def __init__(self, repo, vetva="main", token=None):
        if not repo:
            raise SystemExit("GitHub repo nie je nastavené. Spusti: planovac.py github-init VLASTNIK/REPO")
        self.repo, self.vetva = repo, vetva
        self.token = token or token_zo_suboru("github-token")

    def _req(self, metoda, cesta, telo=None, raw=False):
        url = f"https://api.github.com/{cesta.lstrip('/')}"
        hl = {"Authorization": f"Bearer {self.token}", "X-GitHub-Api-Version": "2022-11-28",
              "Accept": "application/vnd.github.raw" if raw else "application/vnd.github+json",
              "User-Agent": "tss-planovac"}
        data = None
        if telo is not None:
            data = json.dumps(telo).encode()
            hl["Content-Type"] = "application/json"
        for pokus in range(3):
            try:
                with urllib.request.urlopen(urllib.request.Request(url, data=data, method=metoda, headers=hl), timeout=120) as r:
                    b = r.read()
                    return b if raw else (json.loads(b.decode()) if b else {})
            except urllib.error.HTTPError as e:
                if e.code >= 500 and pokus < 2:
                    time.sleep(3)
                    continue
                try:
                    sprava = json.loads(e.read().decode()).get("message", "")
                except Exception:
                    sprava = ""
                raise GhChyba(f"GitHub {e.code}: {sprava} ({metoda} {cesta.split('?')[0]})", e.code)
            except urllib.error.URLError as e:
                if pokus < 2:
                    time.sleep(5)
                    continue
                raise GhChyba(f"GitHub nedostupný: {e.reason}")

    def info(self):
        return self._req("GET", f"repos/{self.repo}")

    def subor(self, cesta):
        try:
            return self._req("GET", f"repos/{self.repo}/contents/{urllib.parse.quote(cesta)}?ref={self.vetva}", raw=True)
        except GhChyba as e:
            if e.kod == 404:
                return None
            raise

    def zoznam(self, cesta):
        try:
            r = self._req("GET", f"repos/{self.repo}/contents/{urllib.parse.quote(cesta)}?ref={self.vetva}")
        except GhChyba as e:
            if e.kod == 404:
                return []
            raise
        return r if isinstance(r, list) else [r]

    def commit(self, pridat, zmazat, sprava):
        """Jeden commit: pridat {cesta: bajty}, zmazat [cesta]. Pri súbehu s Actions zopakuje."""
        bloby = {}
        for cesta, bajty in pridat.items():
            b = self._req("POST", f"repos/{self.repo}/git/blobs",
                          {"content": base64.b64encode(bajty).decode(), "encoding": "base64"})
            bloby[cesta] = b["sha"]
        for pokus in range(5):
            ref = self._req("GET", f"repos/{self.repo}/git/ref/heads/{self.vetva}")["object"]["sha"]
            strom = self._req("GET", f"repos/{self.repo}/git/commits/{ref}")["tree"]["sha"]
            polozky = [{"path": c, "mode": "100644", "type": "blob", "sha": s} for c, s in bloby.items()]
            polozky += [{"path": c, "mode": "100644", "type": "blob", "sha": None} for c in zmazat]
            novy = self._req("POST", f"repos/{self.repo}/git/trees", {"base_tree": strom, "tree": polozky})["sha"]
            c = self._req("POST", f"repos/{self.repo}/git/commits", {"message": sprava, "tree": novy, "parents": [ref]})["sha"]
            try:
                self._req("PATCH", f"repos/{self.repo}/git/refs/heads/{self.vetva}", {"sha": c, "force": False})
                return c
            except GhChyba as e:
                if e.kod == 422 and pokus < 4:
                    time.sleep(2)
                    continue
                raise


def gh_z_konfiguracie(data, povinne=True):
    g = data["github"]
    if not g.get("repo"):
        if povinne:
            raise SystemExit("GitHub repo nie je nastavené. Spusti: planovac.py github-init VLASTNIK/REPO")
        return None
    return GitHub(g["repo"], g.get("vetva", "main"))


def kluc_priecinka(kluc):
    return re.sub(r"[^\w.-]", "_", kluc)


# ======================================================================= priprav (texty.md -> plan.csv)

def _riadky_bloku(riadky, i):
    """Od riadku i nájde prvý blockquote a vráti (text, index za ním)."""
    while i < len(riadky) and not riadky[i].startswith(">"):
        if re.match(r"^\*\*(SK|CZ|EN|HU|DE)\*\*", riadky[i]) or riadky[i].startswith("## "):
            return None, i
        i += 1
    out = []
    while i < len(riadky) and riadky[i].startswith(">"):
        out.append(re.sub(r"^> ?", "", riadky[i]))
        i += 1
    return "\n".join(out).strip(), i


def parsuj_texty(md):
    """{cislo: {jazyk|'*': (text, poznamka)}}"""
    sekcie = {}
    riadky = md.splitlines()
    i = 0
    while i < len(riadky):
        m = re.match(r"^## (\d+)\s*·\s*(.*)$", riadky[i])
        if not m:
            i += 1
            continue
        cislo, nazov = m.group(1), m.group(2)
        texty = {}
        i += 1
        while i < len(riadky) and not riadky[i].startswith("## "):
            mj = re.match(r"^\*\*(SK|CZ|EN|HU|DE)\*\*(.*)$", riadky[i])
            if mj:
                text, i = _riadky_bloku(riadky, i + 1)
                if text:
                    pozn = "čaká na kontrolu rodeným hovoriacim" if "skontrol" in mj.group(2) else ""
                    texty[mj.group(1)] = (text, pozn)
                continue
            if riadky[i].startswith(">") and not texty:
                text, i = _riadky_bloku(riadky, i)
                mjaz = re.search(r"\((SK|CZ|EN|HU|DE)\)", nazov)
                texty[mjaz.group(1) if mjaz else "*"] = (text, "")
                continue
            i += 1
        sekcie[cislo] = texty
    return sekcie


def najdi_priecinok(tyzden, napoveda):
    m = re.match(r"(\d+)-", napoveda)
    if not m:
        return None
    kandidati = sorted(p for p in tyzden.iterdir() if p.is_dir() and p.name.startswith(m.group(1) + "-"))
    return kandidati[0] if len(kandidati) == 1 else None


def priprav_tyzden(tyzden, profily, pribeh=""):
    md = (tyzden / "texty.md").read_text(encoding="utf-8")
    sekcie = parsuj_texty(md)
    mm = re.search(r"(\d{4})-(\d{2})", str(tyzden))
    rok, mesiac_prieč = (int(mm.group(1)), int(mm.group(2))) if mm else (teraz().year, teraz().month)
    # príspevky, ktoré sú už ručne v Business Suite
    uz_v_bs = set()
    for r in md.splitlines():
        if "Naplánované v BS" in r and "✅" in r:
            for b in re.findall(r"\*\*([^*]+)\*\*", r):
                uz_v_bs |= set(re.findall(r"\b\d+[a-z]?\b", b))
    tab = md.split("## Plán zverejnenia", 1)
    if len(tab) < 2:
        raise SystemExit(f"{tyzden}/texty.md nemá sekciu „## Plán zverejnenia“.")
    chyby, riadky = [], []
    for r in tab[1].splitlines():
        if r.startswith("---") or r.startswith("## "):
            break
        if not r.startswith("|"):
            continue
        bunky = [b.strip() for b in r.strip().strip("|").split("|")]
        if len(bunky) < 5 or bunky[0] in ("#", "") or set(bunky[0]) <= set("-: "):
            continue
        pid, datum, asset_txt, grafika, text_ref = bunky[:5]
        md_ = re.search(r"(\d{1,2})\.\s*(\d{1,2})\.\s*(\d{1,2}):(\d{2})", datum)
        if not md_:
            chyby.append(f"{pid}: nečitateľný dátum „{datum}“")
            continue
        d, mes, h, mi = map(int, md_.groups())
        r_ = rok + (1 if mes < mesiac_prieč - 6 else 0)
        cas = f"{r_:04d}-{mes:02d}-{d:02d} {h:02d}:{mi:02d}"
        kluc = max((k for k, p in profily.items() if asset_txt.startswith(p["bs_nazov"])),
                   key=lambda k: len(profily[k]["bs_nazov"]), default=None)
        if not kluc:
            chyby.append(f"{pid}: neznámy asset „{asset_txt}“")
            continue
        obrazky, priecinok = [], None
        for tok in re.findall(r"`([^`]+)`", grafika):
            if "/" in tok:
                napoveda, subor = tok.split("/", 1)
                priecinok = najdi_priecinok(tyzden, napoveda)
            else:
                subor = tok
            if priecinok is None:
                chyby.append(f"{pid}: nenašiel som priečinok pre „{tok}“")
                continue
            obrazky.append(f"{priecinok.name}/{subor}")
        mt = re.match(r"(\d+)\s*(SK|CZ|EN|HU|DE)?", text_ref)
        if not mt:
            chyby.append(f"{pid}: nečitateľný odkaz na text „{text_ref}“")
            continue
        jazyk = mt.group(2) or profily[kluc]["jazyk"]
        sek = sekcie.get(mt.group(1), {})
        text, pozn = sek.get(jazyk) or sek.get("*") or ("", "")
        if not text:
            chyby.append(f"{pid}: v texty.md chýba text {mt.group(1)} {jazyk}")
        tyzden_meno = re.sub(r"\W", "", tyzden.name)
        riadky.append({
            "id": f"{rok}-{tyzden_meno}-{pid}", "datum_cas": cas, "asset": kluc, "jazyk": jazyk,
            "obrazky": " | ".join(obrazky), "text": text,
            "pribeh": "+".join(profily[kluc]["kanaly"]) if pribeh == "auto" else pribeh,
            "preskocit": "áno" if pid in uz_v_bs else "",
            "poznamka": "; ".join(x for x in [pozn, "už naplánované ručne v BS" if pid in uz_v_bs else ""] if x),
        })
    return riadky, chyby


def tyzdne_v(cesta):
    cesta = Path(cesta).resolve()
    if (cesta / "texty.md").exists() or (cesta / "plan.csv").exists():
        return [cesta]
    return sorted(p for p in cesta.iterdir() if p.is_dir() and ((p / "texty.md").exists() or (p / "plan.csv").exists()))


def prikaz_priprav(a):
    data = nacitaj_profily()
    spolu = 0
    for tyzden in tyzdne_v(a.cesta):
        if not (tyzden / "texty.md").exists():
            continue
        ciel = tyzden / "plan.csv"
        if ciel.exists() and not a.prepisat:
            print(f"• {ciel} už existuje (prepíš s --prepisat). Preskakujem.")
            continue
        riadky, chyby = priprav_tyzden(tyzden, data["profily"], pribeh=a.pribeh)
        for c in chyby:
            print(f"  ❌ {tyzden.name}: {c}")
        with open(ciel, "w", encoding="utf-8-sig", newline="") as f:
            w = csv.DictWriter(f, fieldnames=STLPCE, delimiter=";", quoting=csv.QUOTE_ALL)
            w.writeheader()
            w.writerows(riadky)
        spolu += len(riadky)
        print(f"✓ {ciel.relative_to(TU.parent) if TU.parent in ciel.parents else ciel}: {len(riadky)} riadkov")
    print(f"Spolu {spolu} naplánovaní. Ďalší krok: python3 06_planovac/planovac.py naplanuj {a.cesta}")


# ======================================================================= kontroly

def citaj_plan(csv_subor):
    with open(csv_subor, encoding="utf-8-sig", newline="") as f:
        riadky = list(csv.DictReader(f, delimiter=";"))
    for r in riadky:
        r["_zdroj"] = csv_subor
        r["_obrazky"] = [csv_subor.parent / x.strip() for x in (r.get("obrazky") or "").split("|") if x.strip()]
    return riadky


def okno_text(okno):
    """Okno GitHub cronu (UTC) ako miestny čas dnes."""
    d = teraz().replace(hour=0, minute=0, second=0, microsecond=0).astimezone(timezone.utc)
    od = d.replace(hour=okno[0]).astimezone(TZ)
    do = d.replace(hour=okno[1], minute=59).astimezone(TZ)
    return f"{od:%H:%M}–{do:%H:%M}"


def skontroluj(r, profily, obsadene, cas_teraz, gh_konf):
    chyby, varovania = [], []
    prof = profily.get(r.get("asset", ""))
    if not prof:
        return None, [f"neznámy asset „{r.get('asset')}“"], []
    kanaly = list(prof["kanaly"])
    text = (r.get("text") or "").strip()
    jazyk = (r.get("jazyk") or "").strip().upper()
    # jazyk
    if jazyk != prof["jazyk"]:
        chyby.append(f"jazyk {jazyk} nesedí na profil (má byť {prof['jazyk']})")
    if prof.get("cta") and prof["cta"] not in text:
        if "bez CTA" in (r.get("poznamka") or ""):  # výnimka schválená Martinom 7. 12. 2026 (napr. vianočné prianie)
            varovania.append("bez CTA (schválená výnimka)")
        else:
            chyby.append(f"chýba CTA „{prof['cta']}“ (zlý jazyk alebo text?)")
    znaky = set(text)
    if prof["jazyk"] == "SK" and znaky & ZNAKY_CZ:
        chyby.append(f"text vyzerá česky ({''.join(sorted(znaky & ZNAKY_CZ))}) na SK profile")
    if prof["jazyk"] == "CZ" and znaky & ZNAKY_SK:
        chyby.append(f"text vyzerá slovensky ({''.join(sorted(znaky & ZNAKY_SK))}) na CZ profile")
    if prof["jazyk"] in ("EN", "DE", "HU") and znaky & ZNAKY_SKCZ:
        chyby.append(f"text obsahuje SK/CZ znaky na {prof['jazyk']} profile")
    if prof["jazyk"] == "HU" and not znaky & (ZNAKY_HU | set("öü")):
        varovania.append("text nevyzerá maďarsky")
    # obsah
    if not text:
        chyby.append("prázdny text")
    if m := RE_CENY.search(text):
        chyby.append(f"možná cena/zľava: „{m.group(0)}“")
    if m := RE_ODKAZ.search(text):
        chyby.append(f"odkaz/web v texte: „{m.group(0)}“")
    if m := RE_PROMO.search(text):
        varovania.append(f"promo slovo „{m.group(0)}“, skontroluj")
    for z in ZNACKY:
        if z != prof["znacka"].lower() and re.search(rf"\b{z}\b", text, re.I):
            chyby.append(f"zmienka o inej značke: {z}")
    if "IG" in kanaly:
        if len(text) > 2200:
            chyby.append("IG text dlhší ako 2200 znakov")
        if text.count("#") > 30:
            chyby.append("viac ako 30 hashtagov")
    # obrázky
    obr = r["_obrazky"]
    if not obr:
        chyby.append("žiadny obrázok")
    if len(obr) > 10:
        chyby.append("viac ako 10 obrázkov")
    for p in obr:
        if not p.exists():
            chyby.append(f"chýba súbor {p.parent.name}/{p.name}")
            continue
        if je_video(p):
            if len(obr) > 1:
                chyby.append("reel = práve jedno .mp4, bez ďalších súborov")
            chyby += kontrola_videa(p)
            continue
        if p.suffix.lower() not in (".png", ".jpg", ".jpeg"):
            chyby.append(f"nepodporovaný formát {p.name}")
        if p.stat().st_size > 8 * 1024 * 1024:
            chyby.append(f"{p.name} > 8 MB")
        rz = rozmery_obrazka(p)
        if rz and "IG" in kanaly and not (0.8 - 0.01 <= rz[0] / rz[1] <= 1.91):
            chyby.append(f"{p.name}: pomer strán {rz[0]}×{rz[1]} IG nepovolí (4:5 až 1,91:1)")
    # čas
    try:
        cas = parse_cas(r.get("datum_cas", ""))
    except ValueError:
        return prof, chyby + [f"zlý formát času „{r.get('datum_cas')}“ (RRRR-MM-DD HH:MM)"], varovania
    if "FB" in kanaly:
        if cas < cas_teraz + FB_MIN_PREDSTIH:
            chyby.append("FB čas musí byť aspoň 10 min v budúcnosti")
        elif cas > cas_teraz + FB_MAX_PREDSTIH:
            chyby.append("FB sa dá naplánovať max. 30 dní dopredu, tento riadok spusti neskôr")
    pr = (r.get("pribeh") or "").upper().replace(" ", "")
    ide_do_fronty = "IG" in kanaly or bool(pr)
    if ide_do_fronty:
        if cas < cas_teraz + IG_MIN_PREDSTIH:
            chyby.append("IG čas je v minulosti alebo o menej ako 20 min")
        okno = gh_konf["okno_utc"]
        if gh_konf.get("rezim") == "okno" and not (okno[0] <= cas.astimezone(timezone.utc).hour <= okno[1]):
            chyby.append(f"IG čas mimo okna GitHub Actions (dnes {okno_text(okno)} miestneho času)")
    # príbeh
    if pr and not set(pr.split("+")) <= {"FB", "IG"}:
        chyby.append(f"stĺpec pribeh: „{r.get('pribeh')}“ (povolené FB, IG, FB+IG)")
    for k in [x for x in pr.split("+") if x]:
        if k not in kanaly:
            chyby.append(f"príbeh {k}: profil nemá kanál {k}")
    # duplicity
    for k in kanaly:
        if (r["id"], r["asset"], k) in obsadene:
            varovania.append(f"{k} už naplánované skôr (preskočí sa)")
    if r.get("poznamka"):
        varovania.append(r["poznamka"])
    return prof, chyby, varovania


# ======================================================================= odoslanie

def nahraj_foto(page, ptok, meno, bajty):
    """Nezverejnená fotka pre príspevok. Niektoré stránky (Pandora Alarm Česko, 30. 11. 2026)
    odmietajú temporary=true chybou #200, vtedy sa nahrá bez neho (zostane nezverejnená)."""
    try:
        return api("POST", f"{page}/photos", ptok, {"published": "false", "temporary": "true"},
                   subory={"source": (meno, bajty)})
    except Exception as e:
        if "(#200)" not in str(e):
            raise
        return api("POST", f"{page}/photos", ptok, {"published": "false"}, subory={"source": (meno, bajty)})


def naplanuj_fb(r, prof, tok, cas):
    page = prof["fb_page_id"]
    ptok = tok.stranka(page)
    if je_video(r["_obrazky"][0]):
        vid, odp = fb_video(page, ptok, "video_reels", r["_obrazky"][0].read_bytes(),
                            {"video_state": "SCHEDULED", "scheduled_publish_time": str(int(cas.timestamp())),
                             "description": r["text"]})
        if not odp.get("success"):
            raise ApiChyba(f"FB reel {vid}: Meta naplánovanie nepotvrdila")
        return vid, int(cas.timestamp())
    media = []
    for p in r["_obrazky"]:
        f = nahraj_foto(page, ptok, p.name, p.read_bytes())
        media.append(f["id"])
    par = {"message": r["text"], "published": "false", "scheduled_publish_time": str(int(cas.timestamp())),
           "unpublished_content_type": "SCHEDULED"}
    for i, mid in enumerate(media):
        par[f"attached_media[{i}]"] = json.dumps({"media_fbid": mid})
    post = api("POST", f"{page}/feed", ptok, par)
    over = api("GET", post["id"], ptok, {"fields": "is_published,scheduled_publish_time"})
    if over.get("is_published"):
        raise ApiChyba(f"POZOR: príspevok {post['id']} je už zverejnený!")
    return post["id"], over.get("scheduled_publish_time")


def polozka_fronty(r, prof, profily, cas, typ):
    """Pripraví položku fronty (IG príspevok/príbeh, FB príbeh) ako súbory pre repo."""
    kluc = f"{r['id']}__{r['asset']}__{typ}"
    priec = f"fronta/{kluc_priecinka(kluc)}"
    obrazky = r["_obrazky"][:1] if typ.endswith("pribeh") else r["_obrazky"]
    subory, mena = {}, []
    for i, p in enumerate(obrazky, 1):
        meno = f"{i:02d}.mp4" if je_video(p) else f"{i:02d}.jpg"
        subory[f"{priec}/{meno}"] = (p.read_bytes() if je_video(p) else
                                     pribeh_bajty(p) if typ.endswith("pribeh") else jpeg_bajty(p))
        mena.append(meno)
    hosting = prof.get("fb_page_id") or profily[prof["hosting_fb_page"]]["fb_page_id"]
    polozka = {
        "kluc": kluc, "id": r["id"], "asset": r["asset"], "typ": typ, "cas": cas.isoformat(),
        "text": r["text"] if typ == "ig" else "", "obrazky": mena, "ig_user_id": prof.get("ig_user_id"),
        "fb_page_id": prof.get("fb_page_id"), "hosting_page_id": hosting,
        "stav": "caka", "pokusy": 0, "chyba": "",
    }
    subory[f"{priec}/polozka.json"] = json.dumps(polozka, ensure_ascii=False, indent=2).encode("utf-8")
    return kluc, subory


def casy_vo_fronte(nove=()):
    """Časy čakajúcich položiek fronty (z logu na Disku + práve pridávané)."""
    casy = set(nove)
    for (_, _, kanal), u in aktivne_zaznamy().items():
        if u["stav"] == "vo_fronte" and u.get("datum_cas"):
            try:
                casy.add(parse_cas(u["datum_cas"]))
            except ValueError:
                pass
    return {c for c in casy if c > teraz() - MAX_MESKANIE}


def workflow_text(gh_konf, casy):
    if gh_konf.get("rezim") == "okno":
        o = gh_konf["okno_utc"]
        rozvrh = f'  schedule:\n    - cron: "*/15 {o[0]}-{o[1]} * * *"   # UTC, každých 15 min v okne\n'
    else:
        riadky = set()
        for c in casy:
            for posun in PRESNE_POSUNY_MIN:
                t = (c + timedelta(minutes=posun)).astimezone(timezone.utc)
                riadky.add((t.month, t.day, t.hour, t.minute))
        rozvrh = ("  schedule:   # UTC, len v časoch príspevkov (+2, +32, +92 min); prepisuje planovac.py\n" +
                  "".join(f'    - cron: "{mi} {h} {d} {mo} *"\n' for mo, d, h, mi in sorted(riadky))) if riadky else ""
    return WORKFLOW.replace("__ROZVRH__\n", rozvrh)


def subory_skriptu(gh_konf, casy=()):
    """planovac.py + profily.json + workflow, aby Actions bežal vždy s aktuálnou verziou a rozvrhom."""
    return {"planovac.py": Path(__file__).read_bytes(), "profily.json": PROFILY_SUBOR.read_bytes(),
            WORKFLOW_CESTA: workflow_text(gh_konf, casy_vo_fronte(casy)).encode("utf-8")}


def prikaz_naplanuj(a):
    data = nacitaj_profily()
    profily = data["profily"]
    plan = []
    for t in tyzdne_v(a.cesta):
        if (t / "plan.csv").exists():
            plan += citaj_plan(t / "plan.csv")
        else:
            print(f"⚠️  {t.name}: chýba plan.csv (vytvor: planovac.py priprav {t})")
    if a.len:
        chcene = {x.strip() for x in a.len.split(",")}
        plan = [r for r in plan if r["id"] in chcene or r["id"].rsplit("-", 1)[-1] in chcene]
    if not plan:
        raise SystemExit("Žiadne riadky na spracovanie.")
    gh = None
    if a.odoslat:
        gh = gh_z_konfiguracie(data, povinne=False)
        synchronizuj_log(gh)
    plan.sort(key=lambda r: (r.get("datum_cas", ""), r.get("asset", "")))
    obsadene = aktivne_zaznamy()
    cas_teraz = teraz()

    vysledky, n_chyb = [], 0
    for r in plan:
        prof, chyby, var = skontroluj(r, profily, obsadene, cas_teraz, data["github"])
        preskocit = (r.get("preskocit") or "").strip().lower() in ("áno", "ano", "a", "x", "1", "yes")
        if prof and not prof.get("overene") and a.odoslat:
            chyby.append("profil nie je overený cez API (spusti: planovac.py profily)")
        kanaly = [k for k in (prof["kanaly"] if prof else []) if (r["id"], r["asset"], k) not in obsadene]
        if a.len_fb:
            kanaly = [k for k in kanaly if k == "FB"]
            chyby = [c for c in chyby if not c.startswith("IG ")]
            r["pribeh"] = ""
        r["_pribehy"] = [t_ for t_ in [("fb_pribeh" if k == "FB" else "ig_pribeh")
                                         for k in (r.get("pribeh") or "").upper().replace(" ", "").split("+") if k]
                         if (r["id"], r["asset"], t_) not in obsadene]
        stav = "CHYBA" if chyby else ("preskočí sa" if preskocit or not (kanaly or r["_pribehy"]) else ("varovanie" if var else "OK"))
        if chyby and not preskocit:
            n_chyb += 1
        vysledky.append((r, prof, kanaly, chyby, var, stav, preskocit))

    # tabuľka
    print(f"\n{'#':>2}  {'ID':<16} {'Čas':<16} {'Asset':<12} {'Kanály':<6} {'Jaz':<3} {'Obr':>3}  {'Text':<38} Stav")
    print("-" * 118)
    for i, (r, prof, kanaly, chyby, var, stav, _) in enumerate(vysledky, 1):
        pr = (r.get("pribeh") or "").upper()
        kan = "+".join(kanaly) if prof and kanaly else ("+".join(prof["kanaly"]) if prof else "?")
        print(f"{i:>2}  {r['id'][-16:]:<16} {r.get('datum_cas',''):<16} {r.get('asset',''):<12} {kan:<6} "
              f"{r.get('jazyk',''):<3} {len(r['_obrazky']):>3}  {skrat(r.get('text','').splitlines()[0] if r.get('text') else '', 38):<38} "
              f"{stav}{'  +príbeh ' + pr if pr else ''}")
        for c in chyby:
            print(f"{'':>6}❌ {c}")
        for v in var:
            print(f"{'':>6}⚠️  {v}")
    na_odoslanie = [v for v in vysledky if not v[3] and not v[6] and (v[2] or v[0]["_pribehy"])]
    fb = sum("FB" in v[2] for v in na_odoslanie)
    ig = sum("IG" in v[2] for v in na_odoslanie)
    print("-" * 118)
    print(f"V pláne: {len(vysledky)} naplánovaní · na odoslanie: {len(na_odoslanie)} (FB natívne: {fb}, IG fronta GitHub: {ig})"
          f" · príbehy: {sum(len(v[0]['_pribehy']) for v in na_odoslanie)}"
          f" · preskočí sa: {sum(1 for v in vysledky if v[6] or (not v[3] and not v[2] and not v[0]['_pribehy']))} · chyby: {n_chyb}")

    if not a.odoslat:
        print("\nDRY-RUN: nič sa neodoslalo. Na odoslanie pridaj --odoslat (len po schválení Martinom).")
        return
    if n_chyb:
        raise SystemExit("\nNajprv oprav chyby (alebo daj riadku preskocit=áno). Nič sa neodoslalo.")
    if not na_odoslanie:
        print("Nie je čo odoslať.")
        return
    treba_frontu = any("IG" in v[2] or v[0].get("pribeh") for v in na_odoslanie)
    if treba_frontu and gh is None:
        raise SystemExit("IG potrebuje GitHub frontu: najprv planovac.py github-init VLASTNIK/REPO "
                         "(alebo pošli len FB s --len-fb). Nič sa neodoslalo.")
    if not a.ano:
        odp = input(f"\nNaplánovať {len(na_odoslanie)} príspevkov? Napíš ANO: ").strip()
        if odp != "ANO":
            raise SystemExit("Zrušené, nič sa neodoslalo.")

    tok = Tokeny()
    fronta_subory, fronta_udalosti = {}, []
    for r, prof, kanaly, _, _, _, _ in na_odoslanie:
        cas = parse_cas(r["datum_cas"])
        zaklad = {"id": r["id"], "asset": r["asset"], "datum_cas": r["datum_cas"], "jazyk": r["jazyk"],
                  "obrazky": [str(p.relative_to(TU.parent)) if TU.parent in p.parents else str(p) for p in r["_obrazky"]],
                  "text_zaciatok": skrat(r["text"], 60)}
        typy = (["ig"] if "IG" in kanaly else []) + r["_pribehy"]
        if "FB" in kanaly:
            try:
                post_id, spt = naplanuj_fb(r, prof, tok, cas)
                log_udalost({**zaklad, "kanal": "FB", "stav": "naplanovane", "fb_post_id": post_id,
                             "page_id": prof["fb_page_id"], "scheduled_publish_time": spt})
                print(f"✓ {r['id']} FB naplánované ({post_id})")
            except (ApiChyba, OSError) as e:
                log_udalost({**zaklad, "kanal": "FB", "stav": "chyba", "chyba": str(e)})
                print(f"❌ {r['id']} FB: {e}")
        for typ in typy:
            kanal = "IG" if typ == "ig" else typ
            if (r["id"], r["asset"], kanal) in obsadene:
                continue
            try:
                kl, sub = polozka_fronty(r, prof, profily, cas, typ)
                fronta_subory.update(sub)
                fronta_udalosti.append({**zaklad, "kanal": kanal, "stav": "vo_fronte", "fronta_kluc": kl})
            except RuntimeError as e:
                log_udalost({**zaklad, "kanal": kanal, "stav": "chyba", "chyba": str(e)})
                print(f"❌ {r['id']} {kanal}: {e}")
    if fronta_subory:
        try:
            nove_casy = [parse_cas(u["datum_cas"]) for u in fronta_udalosti]
            gh.commit({**fronta_subory, **subory_skriptu(data["github"], nove_casy)}, [],
                      f"Fronta: {len(fronta_udalosti)} položiek ({teraz():%Y-%m-%d %H:%M})")
            for u in fronta_udalosti:
                log_udalost(u)
                print(f"✓ {u['id']} {u['kanal']} vo fronte GitHub (zverejní Actions o {u['datum_cas']})")
        except GhChyba as e:
            for u in fronta_udalosti:
                log_udalost({**u, "stav": "chyba", "chyba": str(e)})
            print(f"❌ Zápis IG fronty na GitHub zlyhal: {e}. FB časť je naplánovaná, IG pošli znova.")


# ======================================================================= zverejňovanie fronty (GitHub Actions)

def ig_kontajner(ig_id, token, par, video=None):
    """video = bajty .mp4, nahrajú sa priamo do Meta (resumable). Bez neho si Meta stiahne image_url / video_url."""
    k = api("POST", f"{ig_id}/media", token, {**par, "upload_type": "resumable"} if video else par)
    c = k["id"]
    if video:
        nahraj_video(k["uri"], token, video)
    for _ in range(75 if video or "video_url" in par else 30):
        s = api("GET", c, token, {"fields": "status_code"}).get("status_code")
        if s == "FINISHED":
            return c
        if s in ("ERROR", "EXPIRED"):
            raise ApiChyba(f"IG kontajner {c}: {s}")
        time.sleep(4)
    raise ApiChyba(f"IG kontajner {c} nie je pripravený včas")


def verejne_url(tok, page_id, jpg):
    """Nahrá JPEG ako NEZVEREJNENÚ dočasnú fotku stránky a vráti jej CDN adresu (Instagram si ju stiahne)."""
    ptok = tok.stranka(page_id)
    f = api("POST", f"{page_id}/photos", ptok, {"published": "false", "temporary": "true"},
            subory={"source": (jpg.name, jpg.read_bytes())})
    im = api("GET", f["id"], ptok, {"fields": "images"}).get("images") or []
    if not im:
        raise ApiChyba("Nepodarilo sa získať adresu obrázka z FB")
    return max(im, key=lambda x: x.get("width", 0))["source"]


def uz_je_na_ig(p, token):
    """Pri opakovanom pokuse: nebol príspevok predsa zverejnený? (ochrana pred duplikátom)"""
    try:
        r = api("GET", f"{p['ig_user_id']}/media", token, {"fields": "id,caption,timestamp", "limit": "10"})
    except ApiChyba:
        return None
    zac = p["text"][:80]
    for m in r.get("data", []):
        if (m.get("caption") or "")[:80] == zac:
            return m["id"]
    return None


def ig_s_oznacenim(ig, token, par, tagy, pribeh=False):
    """IG kontajner s označenými účtami (profil → ig_oznacit). Ak Meta označenie odmietne, kontajner bez neho."""
    if not tagy:
        return ig_kontajner(ig, token, par)
    if pribeh:
        ut = [{"username": u} for u in tagy]
    else:
        ut = [{"username": u, "x": round(0.5 + 0.12 * (i - (len(tagy) - 1) / 2), 2), "y": 0.85} for i, u in enumerate(tagy)]
    try:
        return ig_kontajner(ig, token, {**par, "user_tags": json.dumps(ut)})
    except ApiChyba as e:
        print(f"⚠️  označenie {', '.join(tagy)} zlyhalo ({e}), zverejňujem bez označenia")
        return ig_kontajner(ig, token, par)


def ig_video(p, subor, token, tagy):
    """Reel alebo video príbeh (22. 12. 2026). Reel: nahratie súboru aj s označením.
    Príbeh: Meta pri nahratí súboru označenie odmieta (kód 1), preto ide cez verejnú adresu v repe; záloha bez označenia."""
    ig = p["ig_user_id"]
    ut = {"user_tags": json.dumps([{"username": u} for u in tagy])} if tagy else {}
    if p["typ"] == "ig_pribeh":
        par, repo = {"media_type": "STORIES"}, os.environ.get("GITHUB_REPOSITORY")
        pokus = {"video_url": f"https://raw.githubusercontent.com/{repo}/{os.environ.get('GITHUB_REF_NAME', 'main')}"
                              f"/fronta/{subor.parent.name}/{subor.name}"} if repo and ut else None
    else:
        par, pokus = {"media_type": "REELS", "caption": p["text"], "share_to_feed": "true", "thumb_offset": "3000"}, {}
    if ut and pokus is not None:
        try:
            return ig_kontajner(ig, token, {**par, **pokus, **ut}, None if pokus else subor.read_bytes())
        except ApiChyba as e:
            print(f"⚠️  označenie {', '.join(tagy)} zlyhalo ({e}), zverejňujem bez označenia")
    return ig_kontajner(ig, token, par, subor.read_bytes())


def zverejni_polozku(p, priec, tok):
    obr = [priec / m for m in p["obrazky"]]
    if p["typ"] == "fb_pribeh":
        ptok = tok.stranka(p["fb_page_id"])
        if je_video(obr[0]):
            vid, odp = fb_video(p["fb_page_id"], ptok, "video_stories", obr[0].read_bytes())
            return odp.get("post_id") or vid
        f = api("POST", f"{p['fb_page_id']}/photos", ptok, {"published": "false"},
                subory={"source": (obr[0].name, obr[0].read_bytes())})
        r = api("POST", f"{p['fb_page_id']}/photo_stories", ptok, {"photo_id": f["id"]})
        return r.get("post_id") or r.get("id")
    token = tok.ig(p)
    if p["typ"] == "ig":   # vždy, nielen pri opakovanom pokuse (ochrana pred duplikátom pri súbežných behoch)
        existuje = uz_je_na_ig(p, token)
        if existuje:
            return existuje
    ig = p["ig_user_id"]
    tagy = (PROFILY_AKTUALNE.get(p["asset"]) or {}).get("ig_oznacit") or []
    if je_video(obr[0]):
        return ig_publikuj(ig, token, ig_video(p, obr[0], token, tagy))
    urls = [verejne_url(tok, p["hosting_page_id"], j) for j in obr]
    if p["typ"] == "ig_pribeh":
        c = ig_s_oznacenim(ig, token, {"media_type": "STORIES", "image_url": urls[0]}, tagy, pribeh=True)
    elif len(urls) == 1:
        c = ig_s_oznacenim(ig, token, {"image_url": urls[0], "caption": p["text"]}, tagy)
    else:
        deti = [ig_s_oznacenim(ig, token, {"image_url": u, "is_carousel_item": "true"}, tagy if i == 0 else [])
                for i, u in enumerate(urls)]
        c = ig_kontajner(ig, token, {"media_type": "CAROUSEL", "children": ",".join(deti), "caption": p["text"]})
    return ig_publikuj(ig, token, c)


def ig_publikuj(ig, token, c):
    """media_publish; pri chybe 9007 (médiá ešte nie sú pripravené, napr. príbeh hneď po príspevku) počká a skúsi znova."""
    for pokus in range(6):
        try:
            return api("POST", f"{ig}/media_publish", token, {"creation_id": c})["id"]
        except ApiChyba as e:
            if "kód 9007/" not in str(e) or pokus == 5:
                raise
            time.sleep(10 * (pokus + 1))


def prikaz_zverejni_splatne(a):
    """Beží v GitHub Actions v klone repa. Zmeny (zmazané položky, log) commitne workflow."""
    koren = Path(a.repo).resolve()
    nacitaj_profily(koren / "profily.json")
    log_repo = koren / "log" / "udalosti.jsonl"
    if not os.environ.get("META_TOKEN", "").strip():
        print("❌ Chýba secret META_TOKEN (repo → Settings → Secrets and variables → Actions).")
        sys.exit(1)
    tok = Tokeny()
    if a.over:
        try:
            me = api("GET", "me", tok.system, {"fields": "id,name"})
            print(f"✓ Meta token platí (systémový používateľ: {me.get('name')}).")
        except ApiChyba as e:
            print(f"❌ Meta token neplatí: {e}")
            sys.exit(1)
    zlyhanie = False
    polozky = sorted((koren / "fronta").glob("*/polozka.json"))
    splatne = 0
    for pj in polozky:
        p = json.loads(pj.read_text(encoding="utf-8"))
        if p["stav"] != "caka":
            continue
        cas = datetime.fromisoformat(p["cas"])
        if cas.tzinfo is None:  # poistka: čas bez pásma = miestny čas
            cas = cas.replace(tzinfo=TZ)
        if cas > teraz():
            continue
        splatne += 1
        zaklad = {"id": p["id"], "asset": p["asset"], "kanal": "IG" if p["typ"] == "ig" else p["typ"],
                  "fronta_kluc": p["kluc"], "datum_cas": cas.astimezone(TZ).strftime("%Y-%m-%d %H:%M")}
        if teraz() - cas > MAX_MESKANIE:
            p["stav"] = "zmeskane"
            log_udalost({**zaklad, "stav": "zmeskane", "chyba": f"meškanie {(teraz() - cas).total_seconds() / 3600:.1f} h, nezverejnené"}, log_repo)
            print(f"⚠️  {p['kluc']}: zmeškané o viac ako 6 h, NEzverejnené")
            zlyhanie = True
        else:
            try:
                media_id = zverejni_polozku(p, pj.parent, tok)
                log_udalost({**zaklad, "stav": "zverejnene", "media_id": media_id,
                             "meskanie_min": int((teraz() - cas).total_seconds() // 60)}, log_repo)
                shutil.rmtree(pj.parent)
                print(f"✓ {p['kluc']}: zverejnené ({media_id})")
                continue
            except (ApiChyba, OSError) as e:
                p["pokusy"] += 1
                p["chyba"] = str(e)
                print(f"❌ {p['kluc']}: pokus {p['pokusy']}: {e}")
                zlyhanie = True
                if p["pokusy"] >= MAX_POKUSOV:
                    p["stav"] = "chyba"
                    log_udalost({**zaklad, "stav": "chyba", "chyba": str(e)}, log_repo)
                    zlyhanie = True
        pj.write_text(json.dumps(p, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"Fronta: {len(polozky)} položiek, splatných: {splatne}.")
    if zlyhanie:
        sys.exit(1)  # GitHub pošle e-mail o zlyhanom behu


WORKFLOW = """# Vygenerované príkazom planovac.py. Neupravovať ručne.
# Bezpečnosť (repo môže byť verejné): len schedule + workflow_dispatch (žiadne pull_request*),
# minimálne oprávnenia, akcie pripnuté na commit SHA, žiadne vypisovanie tokenu ani set -x.
name: Zverejni IG frontu
on:
__ROZVRH__
  workflow_dispatch: {}
permissions:
  contents: write   # len na commit fronty a logu
concurrency:
  group: zverejni
  cancel-in-progress: false
jobs:
  zverejni:
    runs-on: ubuntu-latest
    timeout-minutes: 30
    steps:
      - uses: actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1  # v7.0.1
        with:
          ref: ${{ github.ref_name }}   # aktuálny stav vetvy, nie commit z času spustenia (17. 12.: dva behy za sebou = duplikáty)
      - name: Zverejniť splatné
        env:
          META_TOKEN: ${{ secrets.META_TOKEN }}
        run: python3 planovac.py zverejni-splatne --repo . ${{ github.event_name == 'workflow_dispatch' && '--over' || '' }}
      - name: Uložiť zmeny fronty a log
        if: always()
        run: |
          git config user.name "tss-planovac"
          git config user.email "actions@users.noreply.github.com"
          git add -A
          if git diff --cached --quiet; then exit 0; fi
          git commit -m "Zverejnenie $(date -u +'%Y-%m-%d %H:%M') UTC"
          for i in 1 2 3; do git pull --rebase -q && git push -q && exit 0; sleep 5; done
          exit 1
"""


# ======================================================================= stav, zrušenie, profily, github-init

def prikaz_stav(a):
    data = nacitaj_profily()
    gh = gh_z_konfiguracie(data, povinne=False)
    if gh:
        synchronizuj_log(gh)
        rozvrh = ("okno " + okno_text(data["github"]["okno_utc"]) if data["github"].get("rezim") == "okno"
                  else "len v časoch príspevkov")
        print(f"IG fronta v {gh.repo} (zverejňuje GitHub Actions, {rozvrh}):")
        for d in gh.zoznam("fronta"):
            if d.get("type") != "dir":
                continue
            raw = gh.subor(f"fronta/{d['name']}/polozka.json")
            if not raw:
                continue
            p = json.loads(raw.decode("utf-8"))
            cas = datetime.fromisoformat(p["cas"]).astimezone(TZ)
            print(f"  {cas:%Y-%m-%d %H:%M}  {p['id']:<18} {p['asset']:<12} {p['typ']:<10} {p['stav']}"
                  f"{'  (pokus ' + str(p['pokusy']) + ': ' + p['chyba'][:70] + ')' if p.get('chyba') else ''}")
    else:
        print("GitHub fronta nie je nastavená (planovac.py github-init VLASTNIK/REPO).")
    print("\nAktívne naplánovania (posledný stav z logu):")
    for (pid, asset, kanal), u in sorted(aktivne_zaznamy().items(), key=lambda x: x[1].get("datum_cas", "")):
        print(f"  {u.get('datum_cas','')}  {pid:<18} {asset:<12} {kanal:<10} {u['stav']}"
              f"{'  ' + u.get('fb_post_id', '') if u.get('fb_post_id') else ''}")
    problemy = [u for u in citaj_jsonl(LOG_DISK) if u.get("stav") in ("chyba", "zmeskane")]
    if problemy:
        print("\nChyby a zmeškané (celý log):")
        for u in problemy[-10:]:
            print(f"  {u.get('datum_cas','')}  {u.get('id','')} {u.get('asset','')} {u.get('kanal','')}: {u['stav']} {u.get('chyba','')[:80]}")


def prikaz_zrus(a):
    data = nacitaj_profily()
    gh = gh_z_konfiguracie(data, povinne=False)
    synchronizuj_log(gh)
    aktivne = aktivne_zaznamy()
    ciele = [(k, u) for k, u in aktivne.items()
             if (k[0] in a.id or k[0].rsplit("-", 1)[-1] in a.id) and (not a.asset or k[1] == a.asset)
             and (not a.kanal or k[2].upper().startswith(a.kanal.upper()))]
    if not ciele:
        raise SystemExit("Nenašiel som nič aktívne na zrušenie (pozri planovac.py stav).")
    for (pid, asset, kanal), u in ciele:
        print(f"  {pid} {asset} {kanal} ({u['stav']}, {u.get('datum_cas','')})")
    if not a.ano and input("Zrušiť uvedené? Napíš ANO: ").strip() != "ANO":
        raise SystemExit("Nič sa nezrušilo.")
    tok = None
    zmazat, zrusene = [], []
    for (pid, asset, kanal), u in ciele:
        zaklad = {"id": pid, "asset": asset, "kanal": kanal, "datum_cas": u.get("datum_cas")}
        if u["stav"] == "zverejnene":
            print(f"  ⚠️  {pid} {kanal} je už zverejnené, zmaž ho ručne na profile.")
            continue
        if kanal == "FB":
            try:
                tok = tok or Tokeny()
                api("DELETE", u["fb_post_id"], tok.stranka(u["page_id"]))
                log_udalost({**zaklad, "stav": "zrusene"})
                print(f"  ✓ zrušené {pid} FB")
            except ApiChyba as e:
                print(f"  ❌ {pid} FB: {e}")
        else:
            priec = f"fronta/{kluc_priecinka(u['fronta_kluc'])}"
            subory = [f"{priec}/{s['name']}" for s in gh.zoznam(priec) if s.get("type") == "file"] if gh else []
            if not subory:
                print(f"  ⚠️  {pid} {kanal}: vo fronte už nie je (možno práve zverejnené, pozri stav)")
                continue
            zmazat += subory
            zrusene.append(zaklad)
    if zmazat:
        try:
            gh.commit({}, zmazat, f"Zrušené: {', '.join(z['id'] + ' ' + z['kanal'] for z in zrusene)}")
            for z in zrusene:
                log_udalost({**z, "stav": "zrusene"})
                print(f"  ✓ zrušené {z['id']} {z['kanal']} (vymazané z fronty)")
        except GhChyba as e:
            print(f"  ❌ Zrušenie vo fronte zlyhalo: {e}")


def prikaz_profily(a):
    data = nacitaj_profily()
    tok = Tokeny()
    me = api("GET", "me", tok.system, {"fields": "id,name"})
    print(f"Token patrí: {me.get('name')} ({me.get('id')})")
    try:
        perms = {p["permission"] for p in api("GET", "me/permissions", tok.system).get("data", []) if p.get("status") == "granted"}
        potrebne = {"pages_show_list", "pages_manage_posts", "pages_read_engagement", "instagram_basic",
                    "instagram_content_publish", "business_management"}
        print(f"Oprávnenia: {', '.join(sorted(perms))}")
        if potrebne - perms:
            print(f"⚠️  Chýba: {', '.join(sorted(potrebne - perms))}")
    except ApiChyba as e:
        print(f"(oprávnenia sa nedajú prečítať: {e})")
    ok = True
    for kluc, p in data["profily"].items():
        try:
            if p.get("fb_page_id"):
                r = api("GET", p["fb_page_id"], tok.system, {"fields": "id,name,instagram_business_account{id,username}"})
                tok.stranka(p["fb_page_id"])
                iga = r.get("instagram_business_account") or {}
                if p.get("ig_username"):
                    if iga.get("username") != p["ig_username"]:
                        raise ApiChyba(f"stránka „{r.get('name')}“ má IG „{iga.get('username')}“, čakal som „{p['ig_username']}“")
                    p["ig_user_id"] = iga["id"]
                p["fb_nazov"] = r.get("name")
            else:
                r = api("GET", p["ig_user_id"], tok.system, {"fields": "id,username"})
                if r.get("username") != p["ig_username"]:
                    raise ApiChyba(f"token patrí účtu „{r.get('username')}“, nie {p['ig_username']}")
                p["ig_pristup"] = "system"
                tok.stranka(data["profily"][p["hosting_fb_page"]]["fb_page_id"])
            p["overene"] = True
            print(f"✓ {kluc:<12} FB {p.get('fb_page_id') or '–':<17} IG {p.get('ig_user_id') or '–':<18} {p.get('fb_nazov') or p.get('ig_username')}")
        except ApiChyba as e:
            ok = False
            p["overene"] = False
            print(f"❌ {kluc}: {e}")
    uloz_profily(data)
    print("\nprofily.json uložené." + ("" if ok else " Niektoré profily nie sú overené, tie sa nedajú plánovať."))


def prikaz_github_init(a):
    data = nacitaj_profily()
    repo = a.repo.strip().removeprefix("https://github.com/").removesuffix(".git").strip("/")
    if not re.fullmatch(r"[\w.-]+/[\w.-]+", repo):
        raise SystemExit("Zadaj repo ako VLASTNIK/NAZOV, napr. martin/tss-planovac-fronta")
    gh = GitHub(repo, data["github"].get("vetva", "main"))
    info = gh.info()
    if not info.get("private") and not a.verejne:
        raise SystemExit("❌ Repo je VEREJNÉ: fronta (JPEG + texty) bude viditeľná pár dní pred zverejnením. "
                         "Ak to tak chceš, spusti znova s --verejne.")
    gh.vetva = info.get("default_branch") or gh.vetva
    rezim = "presne" if info.get("private") else "okno"
    data["github"] = {**data["github"], "repo": repo, "vetva": gh.vetva, "rezim": rezim}
    uloz_profily(data)
    readme = ("# TSS plánovač – fronta IG\n\nSúkromné repo. Spravuje ho `06_planovac/planovac.py` na Google Disku.\n"
              "`fronta/` = čakajúce IG príspevky, `log/` = čo GitHub Actions zverejnil. Neupravovať ručne.\n")
    c = gh.commit({**subory_skriptu(data["github"]), "README.md": readme.encode("utf-8")}, [], "Nastavenie plánovača")
    print(f"✓ {repo} ({gh.vetva}, {'súkromné' if info.get('private') else 'verejné'}): nahraný workflow, planovac.py "
          f"a profily.json (commit {c[:7]}).")
    print("  Rozvrh: " + ("každých 15 min v okne " + okno_text(data["github"]["okno_utc"]) if rezim == "okno"
                         else "len v časoch príspevkov (+2, +32, +92 min), prepíše sa pri každom naplanuj --odoslat"))
    print("Ďalej: v repe Settings → Secrets and variables → Actions → META_TOKEN (pozri NASTAVENIE.md) "
          "a v záložke Actions spusti „Zverejni IG frontu“ → Run workflow.")


# ======================================================================= CLI

def main():
    ap = argparse.ArgumentParser(description="TSS plánovač FB/IG cez Meta Graph API")
    sp = ap.add_subparsers(dest="prikaz", required=True)

    p = sp.add_parser("priprav", help="z texty.md + PNG vytvorí plan.csv (týždeň alebo celý mesiac)")
    p.add_argument("cesta", help="napr. 05_vystupy/2026-12/T49 alebo 05_vystupy/2026-12")
    p.add_argument("--prepisat", action="store_true", help="prepísať existujúci plan.csv")
    p.add_argument("--pribeh", default="auto",
                   help="príbeh: auto = na všetkých kanáloch profilu (predvolené, Martin 7. 12. 2026), FB, IG, FB+IG, alebo \"\" = žiadny")
    p.set_defaults(f=prikaz_priprav)

    p = sp.add_parser("naplanuj", help="skontroluje plan.csv a vypíše tabuľku; s --odoslat naplánuje")
    p.add_argument("cesta")
    p.add_argument("--odoslat", action="store_true", help="naozaj odoslať (inak len dry-run)")
    p.add_argument("--len", help="len vybrané ID, napr. 6 alebo 2026-T49-1a (čiarkou viac)")
    p.add_argument("--len-fb", action="store_true", help="len FB časť (IG sa doplní neskôr tým istým príkazom)")
    p.add_argument("--ano", action="store_true", help="bez otázky ANO (len po výslovnom schválení)")
    p.set_defaults(f=prikaz_naplanuj)

    p = sp.add_parser("stav", help="IG fronta na GitHube a aktívne naplánovania")
    p.set_defaults(f=prikaz_stav)

    p = sp.add_parser("zrus", help="zruší naplánovaný príspevok (FB v Meta, IG vo fronte)")
    p.add_argument("id", nargs="+")
    p.add_argument("--asset")
    p.add_argument("--kanal", help="FB, IG, fb_pribeh, ig_pribeh")
    p.add_argument("--ano", action="store_true")
    p.set_defaults(f=prikaz_zrus)

    p = sp.add_parser("profily", help="overí Meta token a načíta/overí ID stránok a IG účtov")
    p.set_defaults(f=prikaz_profily)

    p = sp.add_parser("github-init", help="nastaví súkromné repo pre IG frontu (workflow + skript)")
    p.add_argument("repo", help="VLASTNIK/NAZOV")
    p.add_argument("--verejne", action="store_true", help="potvrdenie, že repo je verejné (fronta viditeľná)")
    p.set_defaults(f=prikaz_github_init)

    p = sp.add_parser("zverejni-splatne", help="(GitHub Actions) zverejní splatné položky fronty")
    p.add_argument("--repo", default=".")
    p.add_argument("--over", action="store_true", help="overiť Meta token (pri ručnom spustení)")
    p.set_defaults(f=prikaz_zverejni_splatne)

    a = ap.parse_args()
    a.f(a)


if __name__ == "__main__":
    main()
