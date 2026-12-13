# Character regularity from discriminant bounds at split points

Call a point split here if the kernel and range of its conjugation difference
are complementary. `HasSplitRegularTraceBounds` asks that every smooth Haar
representative of the trace on the regular locus satisfy
`HasLocalRegularDiscriminantBound` at every such point. It quantifies over
proofs of trace class for the integrated action so that the trace functional
is defined. This is a sufficient condition for the character theorem. The
bounds themselves are hypotheses.

## Local extension

`IsHarishChandraCasimirEigenDistribution.exists_localHaar_of_bound` applies
to an invariant Casimir eigendistribution with a smooth regular representative.
The normalized exponential chart at the given split point yields a distribution
on a fixed Lie algebra. Multiplying it by the square root of the slice density
and restricting to a smaller neighborhood gives the invariant quadratic
eigendistribution of `HarishChandraExponentialWeightedSliceEigen`.

Use additive Haar measure on the fixed space with its inherited norm.
`HarishChandraFixedSliceTests` gives the regular test formula for the weighted
factor. `HarishChandraFixedSliceBound` supplies measurability and transfers
the given group bound to the fixed space. The weighted function vanishes off
the regular locus by construction. The local density theorem for quadratic
eigendistributions now gives a locally integrable representative near zero.
Remove the positive half-density and transport the resulting factor density
back to the group using the exponential chart.

## Trace character

For an irreducible unitary representation admissible on a compact subgroup,
finiteness of the component group supplies the trace-class theorem. Take a
smooth representative of the trace on the regular set. The trace is an
invariant Casimir eigenfunctional, so the assumed bounds give local Haar
representation at split points by the preceding argument. The globalization
in `HarishChandraLocalHaarRepresentative` then gives a regular character
function, including the trace formula on all tests and pointwise central
covariance.
