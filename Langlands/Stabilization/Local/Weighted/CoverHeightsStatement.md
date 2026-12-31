# Transport of chamber heights and Arthur's weights

`CoverHeightsLaws` states the weight calculation of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.3.3, p. 349,
with the hypotheses on the Iwasawa factors made explicit. Write \(q\) for
the map from the star group and \(i\) for the inclusion of the target Levi.

`IwasawaMatch` compares two families of `ParabolicHeights` with the
parabolics matched by a bijection \(r\). The map \(q\) carries each Levi
factor to a Levi element whose projected logarithmic height is the image
of the original height under a linear equivalence \(e\). Conjugation by
\(i(u)^{-1}\) carries the images of the star radicals and the star compact
subgroup into the corresponding target subgroups. The latter inclusion
is the part of the choice of \({}^u K^\star\) used by the calculation.
The target Haar measure on the relative real space is the pushforward
under \(e\).

For every \(x\) in the star group the projected height of \(q(x)i(u)\) in
chamber \(j\) is the sum of the projected height of \(u\) and the image
under \(e\) of the height of \(x\) in chamber \(r(j)\). The translation is
common to all chambers. The two Arthur weights, defined by the volumes
of the convex hulls of the negative heights, are equal. The statement
also applies with a larger Levi containing the original one.
