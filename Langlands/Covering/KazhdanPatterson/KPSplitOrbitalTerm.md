# Localized blocks and split orbital terms

The last step of `ScalarSplitting.tsum_localize` can be applied to orbital
functions on actual matrices. `ScalarSplitting.localBlock` selects the
prescribed blocks of a rational Levi element and extends scalars by a field
homomorphism. This operation commutes with powers and takes a rational
scalar translation to the corresponding translation in the target field.
The scalar assertion follows by applying the homomorphism to a scalar
matrix and using its action on roots of unity.

`MatchedOrbitalFactor` at a local element consists of a linear orbital
function invariant under diagonal scalar roots, a covering value and the
identity giving that value as the relative sum. `of_unit` constructs this
factor from `UnitOrbitData.comparison` and `linear_diagonal` under the tame
unit hypotheses. `of_limit` uses `HasUnitDescent.compare_limits` given the
linear diagonal invariance, simultaneous descent at separated powers and
convergence of the two sides. Both constructions require primarity in the
local field. Primarity over the global field alone would be insufficient,
since an irreducible polynomial can split under extension of scalars.

`SplitOrbitalTerm` multiplies local factors at these localized blocks by a
common coefficient. Its linear product is invariant under diagonal roots.
Division by a local root in all coordinates amounts to a diagonal translation
by its inverse. The product formula for relative roots now gives `relative`,
which sums the rational translates of the product to the covering value.

`HasSplitMatch` requires common finite expansions on a given block scalar
orbit and at its covering power. Each term may have a different splitting.
Exchanging the finite sums proves the same relative identity for the two
orbital values. Evaluating the linear expansion at one and at a simultaneous
scalar gives the required diagonal invariance at this orbit. Existence of
the common expansions is a separate hypothesis.
