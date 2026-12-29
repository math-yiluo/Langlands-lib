# The geometric chart and its weight

This derived construction separates geometry from a scalar inducing representation in the split wall calculation of AGIKMS v3, Theorem 1.8.1 and §2. `PhaseCoordinate` records the field, the diagonal on norm-one units and the two scales for the additive character and measure. `PhaseChart` comes from `SplitRadical`, the chosen Weyl element and `MinimalCells` with those scales. Its diagonal belongs to the refined zero Levi by `diagonal_mem_zero`. The change of half sums on its axis is two.

`Weight` relates these coordinates to a one-term wall spectrum by the eigenvalue on every continuous form. Inverting the unit gives the dual character, preserving the additive scales. Transport of the coordinate by the inverse zero Levi map compensates for pullback of the representation by a Weyl lift.

To obtain a weight on a given chart, restrict the representation of the refined zero Levi along `refinementZeroLeviEquiv`. The scalar action pulls back to a scalar action. On a nontrivial space `real_compact` or `complex_compact` supplies a character with exponent zero for every form. Conversely, given the weight, the same identification and the norm-one diagonal membership give `SplitWallChart` for each form. No geometric realization of an arbitrary wall is asserted.
