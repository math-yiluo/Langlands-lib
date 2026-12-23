# Signed cancellation on the product of the infinite orbits

`VanishesOnArchOrbit x a` means that the integral of the joint test `a` on
the product of the local centralizer quotients of `x` is zero for every
family of regular right-invariant measures. This allows each local Haar
normalization to be chosen when evaluating an adelic orbital integral.

For regular semisimple `x`, assume the two signed masses cancel and the
matrix at the distinguished place splits with eigenvalues of equal
absolute value. Then `signed_vanishes_translate` gives this vanishing for
every positive scalar translate. The proof uses `signed_equalModulus_orbit`
from `KPJointEqualModulus` with all other coordinates fixed. In
`integral_weightedEval_eq` the comparison weight is zero at the selected
place and one at all other places. Its product vanishes.

`VanishesOnArchOrbit.splitSource` passes vanishing for every translate of
a joint spherical test to the scalar average under a locally finite measure,
assuming a family of matching operators satisfying `MatchesSplitScalar`.
By `compact_restriction` in `KPJointSplitRestriction` a single compact set
of scalars suffices on the entire orbit. The product orbit map is proper,
so the pullback to the product of the orbit and that compact set has
compact support there. Fubini's theorem now applies. The specialization
`signed_vanishes_splitSource` combines both steps for the signed test.
