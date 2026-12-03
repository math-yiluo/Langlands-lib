# Discriminant in idempotent parabolic descent

Let \(A\) be a finite-dimensional semisimple algebra over a characteristic-zero
nonarchimedean local field \(F\), and let \(e\) be an idempotent of \(A\).
Write \(M=C_A(e)\) and \(U=eA(1-e)\). For \(Y\in M\) regular in \(A\),
`IdempotentParabolicDiscriminantStatement` gives
\[
  |\eta_A(Y)| = |\eta_M(Y)|\,|\det(\operatorname{ad}Y|_U)|^2.
\]
All absolute values are the additive Haar modulus, expressed in the
nonnegative extended reals.

The block coordinates split \(\operatorname{ad}Y\) into its restrictions to
\(M\), \(U\) and \((1-e)Ae\). The trace pairing identifies the two corner
spaces as duals. Cyclicity of the trace identifies their commutator operators
as negative transposes, so their determinants have the same modulus. Ambient
regularity implies regularity in \(M\) and invertibility on \(U\). The corner
characteristic polynomials thus have nonzero constant term. Taking the
trailing coefficient of the product of the three characteristic polynomials
and then taking its modulus gives the formula.

This is the idempotent-block determinant calculation for the weighted
parabolic descent used in Harish-Chandra, *Admissible invariant distributions
on reductive p-adic groups*, AMS, 1999, Lemma 6.4, printed p. 38. The proof
uses `parabolicFourierCoordinates`, `opposite_corner_nondegenerate` and
`mem_regularSet_centralizer` for the block structure and regularity.
