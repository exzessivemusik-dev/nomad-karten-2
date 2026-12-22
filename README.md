# nomad-karten-2

Kompakte Offline-Karten für NOMAD OS. Teil 2 der Kartenpakete, siehe [nomad-karten](https://github.com/exzessivemusik-dev/nomad-karten). Ein Ablauf bei GitHub berechnet weitere Länder Europas alle drei Monate neu aus OpenStreetMap.


- `v2/catalog.json`: verfügbare Länder und Größen
- `v2/LAND/`: gleiches Format je Land, das Verzeichnis enthält zusätzlich die Landesgrenze

`build.mjs` ist das gebündelte Packprogramm.

## Daten und Lizenzen

Kartendaten © [OpenStreetMap-Mitwirkende](https://www.openstreetmap.org/copyright), Open Database License (ODbL). Schema © [OpenMapTiles](https://openmaptiles.org/) (CC BY 4.0). Übersicht und Randfelder über [OpenFreeMap](https://openfreemap.org/), Länderauszug von [Geofabrik](https://download.geofabrik.de/), Berechnung mit [Planetiler](https://github.com/onthegomap/planetiler). Bundesländer © GeoBasis-DE / BKG, übrige Grenzen (`welt.json`) aus Natural Earth, gemeinfrei.
