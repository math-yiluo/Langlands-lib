# Enveloping derivatives on local adelic covers

Let \(p:E\to\mathrm{GL}_r(\mathbb A_K)\) be a homomorphism of
topological groups. For an open \(p\),
`IsArchimedeanSlice.envelopingDerivative` gives a smooth slice of the
derivative by applying the archimedean enveloping action to a
smooth slice of the original function. Translating that slice by
an archimedean element gives a slice at the translated point.
The dependence of derivatives on germs and commutation of
enveloping operators with left translations then give the formula.
It also gives the composition law for slice derivatives.
Left covariance by a scalar passes to derivatives through the
same slice evaluation.

When \(p\) is a local homeomorphism, any finite adelic lift
commutes with sufficiently small purely archimedean lifts.
Their projections commute, and local injectivity near the finite
lift identifies the two products. This gives right finite-level
invariance for all the derivatives of a smooth finite-level
function.

Smooth archimedean slices and finite level together imply continuity.
For elements near the identity, the proof uses the inverse branch of
\(p\) to lift their archimedean component. The remaining factor has
trivial archimedean projection and lies near the identity. Finite level
removes it, leaving the smooth slice evaluated at the archimedean
component. In particular,
`adelicCoverEnvelopingDerivativePreservation` proves that every
enveloping derivative is continuous, archimedean smooth, and of finite
level under these hypotheses.
