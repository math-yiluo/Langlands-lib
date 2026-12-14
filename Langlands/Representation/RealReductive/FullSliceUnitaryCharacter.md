# Regular characters of irreducible unitary representations on the full slice

Suppose $G$ is connected, its zero group equals $G$, and the split Lie
component vanishes. For every irreducible unitary Hilbert representation
and Haar measure on the zero group,
`RealReductiveGroup.exists_regularCharacter_fullSlice_of_unitary` gives a
regular character for any prescribed split character. It satisfies pointwise
covariance for each central element acting by a scalar. Here the regular
character identity applies to all test functions, including those whose
support meets the singular set.

`unitaryManifoldRepresentation` packages the representation with its
admissibility for the maximal compact subgroup. Push the Haar measure to
$G$ by `fullSliceEquiv`. The trace is an invariant eigendistribution, so
`hasLocallyBoundedWeylNumerator_of_eigendistribution` bounds the Weyl
numerator of every smooth regular representative near each point.
In particular the bounds hold at the split points required by
`exists_regularCharacterFunction_of_splitRegularTraceBounds`. This yields a
regular representative on $G$ with scalar covariance and the trace identity.

Transfer the identity back by `fullSliceTestEquiv`, which leaves the test
functions unchanged. `integratedOperator_fullSliceTestEquiv` identifies the
integrated operators, and the measurable embedding transports integrability
and the integral. The restriction remains continuous on the regular locus
since regular elements are Harish-Chandra regular here.

`discreteSeriesRegularCharacter_of_fullSlice` specializes this to
`DiscreteSeriesRegularCharacterStatement` under the same group hypotheses.
Unitarity on the zero group gives unitarity on $G$, and the given central
character specifies the scalar in the covariance formula.
