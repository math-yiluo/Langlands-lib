# Quadratic intertwining for a weighted Lie orbital integral

For regular real angles \(\theta\), multiplication by the linear
Vandermonde sends the angular orbital integral of an ambient test \(F\)
to a function whose angle Laplacian is the weighted angular orbital
integral of the negative-trace Laplacian of \(F\). The test and its
quadratic derivative are smooth and compactly supported on the ambient
matrix algebra. The map `unitaryLieTraceLaplacianTest` packages this
derivative as an ambient test function.

The uniform compactness of conjugators near a regular diagonal gives
one compact set supporting all derivatives of the pulled-back test
at that diagonal. These derivatives depend continuously on the
conjugator by the linear chain rule. Their Bochner integrability
allows the continuous linear trace contraction to commute with the
integral of the second derivative. The chain rule and covariance of
the negative-trace contraction identify the resulting integrand as
the quadratic derivative of \(F\) evaluated at the conjugated matrix.
The Vandermonde product rule then gives the angle identity.

This is the quadratic case of the constant-coefficient radial
differentiation formula for the product unitary Lie algebra.
[Harish-Chandra, *Fourier Transforms on a Semisimple Lie Algebra I*, Theorem 3, p. 225](https://doi.org/10.2307/2372680)
