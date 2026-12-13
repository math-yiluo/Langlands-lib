# Irreducible quotients of cyclic full highest-weight modules

The translation factor in `CompactCartanFundamentalSeriesStatement` has carrier
universe `max u v`, where the ambient real algebra is in `Type u` and the group
is in `Type v`. The following construction takes a finite-dimensional cyclic
Lie module in `Type u` and gives a simple quotient in the required universe.

For a Lie action `d` on a complex vector space `M` and an invariant subspace
`S`, `uliftQuotientLieAction` transports `quotientLieAction` by the canonical
linear equivalence from `M ⧸ S` to `ULift.{v} (M ⧸ S)`. On the image of a
vector `z` the transported action of `X` gives the image of `d X z`.

`exists_simple_cyclicLieQuotient` starts with a nonzero cyclic vector `x`.
Finite dimensionality makes the submodule lattice Noetherian. Choose an
invariant subspace `S` maximal among those omitting `x`, a nonempty family
since it contains zero. Every invariant subspace of the lifted quotient pulls
back to an invariant subspace containing `S`. If the pullback contains `x`,
`cyclicLieSubmodule_le_of_stable` puts the entire module in the pullback.
Otherwise maximality forces the pullback to equal `S`. Surjectivity now gives
irreducibility. The image of `x` is nonzero and its cyclic submodule is
therefore the entire quotient.

`exists_irreducible_fullHighestWeightModule` applies this construction to the
complexified Lie algebra of the real reductive group. The surjection
intertwines all Lie operators, so the Cartan eigenvalue equations and the
vanishing equations for the specified positive root spaces pass to the image
of `x`. The result concerns the full Lie algebra. A compatible compact group
action requires a separate integration argument.
