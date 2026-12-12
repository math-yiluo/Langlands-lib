# Cartan wave propagation on smooth test functions

`CasimirForm.sumOfSquaresTestDerivative` is the family of invariant
derivatives in the horizontal and compact orthonormal directions,
acting on the image of the smooth test functions in \(L^2(G,\mu)\).
The domain is dense for a regular Borel measure. For a measure positive on
open sets and invariant by right multiplication, these derivatives are
skew-symmetric on that domain.

Multiplication by the moving Cartan cutoff preserves the smooth test
domain. Its product rule follows by differentiating along
\(s\mapsto g\exp(sY)\) and identifying the cutoff derivative with
`boundedWaveCutoffDerivative`. The rule passes to the \(L^2\) classes
because the bounded multiplication operators have their pointwise
formulas almost everywhere.

Invariant differentiation preserves the initial support bound. The
localized wave propagation theorem therefore puts the displacement at
time \(t\) in the Cartan support submodule of radius \(r+|t|\) for input
supported in the radius-\(r\) tube. Integrating a profile supported in
\([-T,T]\) gives the support bound \(r+T\).
