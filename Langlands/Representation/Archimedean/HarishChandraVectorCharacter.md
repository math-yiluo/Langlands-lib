# Regular characters in a vector space model

For a real group of the Harish-Chandra class modeled on a finite-dimensional
real normed vector space, `exists_regularCharacterFunction_vector` constructs
a regular character for each Haar measure. The representation is irreducible,
unitary and admissible on the given compact subgroup. Compactness suffices
in this argument.

## Obtaining the split-point estimate

Fix a trace-class witness for the integrated actions and a smooth Haar
representative of the trace on the regular locus. The character trace is
an invariant eigendistribution. Consequently the theorem
`IsSmoothHaarRepresentativeOn.hasLocalCartanExponentialBound` from
`CartanExponentialRegularTrace` bounds the normalized representative
along each full-rank toral subalgebra fixed by the base element.

Suppose the fixed space and the image of the conjugation difference at
that element are complementary. The theorem
`HasToralExponentialBounds.localRegularDiscriminantBound` from
`HarishChandraToralBound` converts these individual estimates into a
single bound near the element on the regular locus. The quantity bounded
is the norm of the representative times the square root of the absolute
value of the first nonzero coefficient of the shifted adjoint
characteristic polynomial. This proves `hasSplitRegularTraceBounds_vector`.

## Extension to all tests

The theorem `exists_regularCharacterFunction_of_splitRegularTraceBounds`
from `HarishChandraSplitBoundExtension` now applies. It uses the estimates
to extend the regular trace formula across the singular set. The resulting
function is continuous on the regular locus and transforms by the central
scalar everywhere. Its product with every smooth compactly supported test
is integrable and integrates to the trace of the trace-class integrated action.
