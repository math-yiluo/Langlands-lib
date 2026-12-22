# Left Haar measure in Jordan coordinates

The chart of `KPRankTwoJordanBorelCoordinates` writes the determinant-norm-one Borel as a product of the idèle group and the Jordan centralizer. `jordanBorelHaar` pushes forward a product measure in the order $a(t)z$, with $a$ the diagonal section of the ratio $\rho$ of lower to upper diagonal entries. For s-finite Haar measures on the two factors, `jordanBorelHaar_isHaarMeasure` proves that this is a left Haar measure, under the stated Borel, separation and countability hypotheses.

The proof uses a general product chart criterion. Left multiplication by $g$ translates the base by $\rho(g)$ and the fibre over $t$ by
$$
a(\rho(g)t)^{-1} g a(t).
$$
This element has ratio one, so belongs to the Jordan centralizer. Tonelli's theorem and translation invariance first in the fibre, then in the base, establish invariance of the pushforward. Finiteness on compact sets and positivity on nonempty open sets follow from the homeomorphism. This gives the Borel integration measure directly from the group law.
