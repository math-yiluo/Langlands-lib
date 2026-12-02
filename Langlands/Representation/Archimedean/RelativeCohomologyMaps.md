# Coefficient maps on relative cohomology of a Harish-Chandra pair

For two pairs of group and Lie algebra actions,
`coefficientIntertwiners` is the subspace of complex-linear maps
intertwining both actions. It uses `Langlands.operatorIntertwiners`
with index the disjoint union of the group and the Lie algebra.

`cohomologyMap` is the map on the prescribed
`HarishChandraPair.cohomology` obtained by postcomposing alternating
cochains with a coefficient intertwiner. This preserves the
vanishing and equivariance conditions on cochains. It commutes with
the Chevalley–Eilenberg differential term by term, since the
intertwiner commutes with the Lie algebra action and with addition.
It therefore preserves cocycles and coboundaries, and descends
to the quotient.

On cocycle representatives the map preserves composition and
identities. The two laws give
`cohomologyMap_injective_of_retraction` for a split injection of
coefficients. The construction is linear in the coefficient
intertwiner, as recorded by `cohomologyMapLinear`.
