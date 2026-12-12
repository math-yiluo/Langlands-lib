# Compact germs in adapted coordinates

`cyclicCompactGermAdaptedCoordinates` transports a compact germ expansion
from \(\gamma\) to \(k\gamma k^{-1}\). It assumes that the determinant
character is trivial on the centralizer of \(\gamma\) and on the
coordinate change \(k\). The ambient Haar measure stays fixed, and the
centralizer and quotient measures are pushed forward by the corresponding
conjugation maps.

The proof transports compatibility by `isCompatible_map_twistedConj`.
The ambient pushforward of the transported centralizer measure is the
pushforward by conjugation on the whole group. This supplies the measure
identity in `cyclicCompactGermConjugation`, whose coefficient multiplier
is one under the hypothesis on \(k\).

`map_conjugatedRestrictionCentralizerMeasures` applies the same ambient
pushforward identity to two independent coordinate changes. If \(\rho\)
is the original restriction map, the new map is
\(\operatorname{Ad}(k_G)\circ\rho\circ\operatorname{Ad}(k_H)^{-1}\).
The equality of the two pushed centralizer measures follows from
functoriality of `Measure.map`.

These are the change-of-basis identities for the compact germ expansions
in Waldspurger III.4 and their use in VIII.1, with the orbital measure
conventions of II.2.
[Waldspurger (1991), *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme fondamental*](https://doi.org/10.4153/CJM-1991-049-5)
