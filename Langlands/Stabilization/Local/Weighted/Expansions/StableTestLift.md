# Lifting a test with zero stable orbital integrals

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.2.8(1), printed p. 339, extends a test on the twisted space
into a neighborhood in the untwisted group. `StableTestLiftStatement`
is the implication from the product chart and rational orbit data used
in that argument.

Write $X$ for the twisted space and $H$ for the model. In
`StableProductChart` the transverse neighborhood $V$ is compact, with
marked origin. The homeomorphism $X(F)\times V\to U$ onto an open set in
$H(F)$ restricts at the origin to the given inclusion. This corresponds to
choosing a compact open neighborhood inside the small central exponential
chart of III.2.8. The function $\psi$ can then be taken to be one on the
entire smaller neighborhood and zero outside. `extend` transports the
product of the source test and this constant function, extending by zero
off $U$.

For each strongly regular stable class in $H$, the hypotheses give either
disjointness of all its rational orbits from $U$, or a single transverse
coordinate and a bijection with the rational representatives of a stable
class in $X$. Each matched pair has the quotient, conjugacy, character
and discriminant compatibilities of `RegularOrbitMap` for that slice.
Here one uses weight one and the fixed quotient Haar measures for the
neutral centralizers. The stable row is the sum of the normalized orbital
integrals, with no division by the number of representatives.

The conclusion gives a right inverse on compact tests preserving vanishing
of every stable row. On invariant quotients it gives surjectivity of
restriction and inclusion of the source stable kernel in the image of the
model stable kernel. The construction of the chart, its slice restrictions
and the stable class correspondence for particular groups remain hypotheses.
