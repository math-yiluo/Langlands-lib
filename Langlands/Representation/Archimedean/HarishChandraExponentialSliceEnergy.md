# Casimir energy on a translated exponential slice

The left regular directional value is the negative of the right-translated differential evaluated on its Lie algebra generator. The proof differentiates inversion at the identity using \(\exp(-X)=\exp(X)^{-1}\). In the bilinear pairing `leftCasimirEnergy`, the two signs cancel. The result is the inverse invariant form applied to the two right-translated covectors.

Let \(a\) be split, so the fixed space of \(\operatorname{Ad}(a)\) and the transverse range are complementary. They are orthogonal for the invariant form. At \(a\exp Y\) for \(Y\) sufficiently small in the fixed Lie algebra, the infinitesimal orbit operator is invertible on the transverse range by the nonzero slice Jacobian. An \(\operatorname{Ad}(a\exp Y)\)-invariant covector therefore annihilates that range. Its real and imaginary form representatives lie in the fixed space and are themselves fixed by \(\operatorname{Ad}(a\exp Y)\). The factorization

\[
\exp(\operatorname{ad}Y)-1
  =\operatorname{expDifferenceFactor}(\operatorname{ad}Y)\operatorname{ad}Y
\]

and the local invertibility of the factor imply that \(\operatorname{ad}Y\) kills both representatives. The translated exponential derivative acts as the identity on them.

`fixedSliceCasimirEnergy` pairs Fréchet differentials by the inverse of the invariant form restricted to the fixed Lie algebra. The theorem `eventually_leftCasimirEnergy_translatedCentralizerExponential` identifies this pairing for the two pullbacks with the ambient Casimir energy when the first test is locally conjugation-invariant. The second test is arbitrary. This is a pointwise first-derivative comparison on the slice.
