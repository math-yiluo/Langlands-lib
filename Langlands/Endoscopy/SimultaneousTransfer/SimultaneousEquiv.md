# The extended transfer and the Levi filtration

This is a formal consequence of the transfer image and the comparison with
proper Levi transfers in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.4.11 (1)–(4), pp. 95–96. The filtration calculation
uses the [proper pieces](Filtration.md) of I.4.12, p. 97.

Assume a comparison of the elliptic transfer $T$ with an extended map $U$.
The [comparison equations](FilteredImage.md) place $U$ in the space of
simultaneous families. Its projection is $T$. If all coordinates are covered
and $T$ has the prescribed projected range, the extended range is exactly the
space of simultaneous families. Indeed, choose a preimage of the projection
of a family. The two families agree by [injectivity of projection](ProjectionInjective.md).
Given the image and injectivity assertions in `Diagram.Image`,
`Layers.Comparison.equiv` packages the resulting bijection as a linear
equivalence. Applying comparison to the inverse gives each proper coordinate
as the transfer of the corresponding constant term.

Assume the source grading and detection on proper invariant cuspidal pieces.
Then for every cutoff $n$, the proper coordinates of $Ux$ of degree at least
$n$ vanish exactly when all the corresponding constant terms of $x$ vanish.
One implication follows immediately by linearity. For the other, descend
from an upper bound for the degrees. At degree $k\ge n$, the leading terms
on representatives are cuspidal and their individual transfers are zero.
Detection gives their vanishing, and the grading detects vanishing on the
whole degree. In particular, the inverse gives a cuspidal class precisely
when every proper coordinate vanishes.
