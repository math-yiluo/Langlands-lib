# Meromorphy of a translated orthant formula

Let \(P\) be a polynomial on a negative orthant with finitely many
coordinates. Substituting \(b_\alpha+a_\alpha(x)\) for the spectral
coordinate in `negativeOrthantRegularizedIntegral` and multiplying by
\(\exp(b_0+a_0(x))\) gives a meromorphic function in linear
coordinates. The maps \(a_\alpha\) and \(a_0\) are complex linear.
If every \(b_\alpha\) is nonzero, the common nonzero-coordinate
locus contains zero.

The proof uses the finite monomial sum in the continued Laplace formula.
For each multi-index \(k\) the denominator is the product of the
powers \((b_\alpha+a_\alpha(x))^{k_\alpha+1}\) and the numerator is a
constant times the entire exponential. In any linear coordinates the
affine factors are holomorphic and nonzero at zero, so their common
nonzero locus is open and dense. On that locus the denominators are
nonzero, and they supply the local meromorphic presentations.

The monomial integrals are those in Delorme, *On the spectral theorem of
Langlands*, §7, p. 24, as formalized by
`negativeOrthantRegularizedIntegral`. The affine dependence and the
exponential prefactor implement the spectral shift and the translation
of the cone vertex in the continued integral.
