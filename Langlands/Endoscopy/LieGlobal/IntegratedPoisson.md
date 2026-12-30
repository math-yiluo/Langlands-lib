# Integrated Poisson summation on the norm-one quotient

`Langlands.Endoscopy.LieGlobal.IntegratedPoissonStatement` concerns a
connected reductive group over a number field. Use the rational Lie
coordinates, invariant nonsingular symmetric Gram matrix, standard
additive character and Fourier normalization of `AdjointPoissonStatement`.
Write $f$ for an adelic Schwartz–Bruhat test and $\widehat f$ for
`lieFourier` of that test.

For each of the two tests, `EllipticContributions` requires
`HasEllipticSpectrum X` whenever the test is nonzero on the conjugate
of a rational Lie vector $X$ by the inverse of a norm-one adelic
point. This is a condition on the actual summands. It does not require
every point of the adelic support to be regular.
`EllipticDescentStatement` gives a sufficient condition using one
projection to a field for each test. The two projections may differ.

With $[G]^1=G(k)\backslash G(\mathbb A)^1$ the asserted identity is

$$
\int_{[G]^1}\sum_{X\in\mathfrak g(k)}
  \widehat f(\operatorname{Ad}(g^{-1})X)\,dg =
\int_{[G]^1}\sum_{X\in\mathfrak g(k)}
  f(\operatorname{Ad}(g^{-1})X)\,dg .
$$

Both integrals use `normOneRationalQuotientHaarMeasure`. For each test,
`ThetaConverges` includes pointwise absolute summability, a uniform
bound on the sum of absolute values and integrability of both the
absolute and the complex sums.

This version of the single-group integral comparison in Waldspurger,
*Le lemme fondamental implique le transfert* (1997), §§10.8–10.11,
uses the rational spectral condition explicitly. Constructing tests
with the two support properties and comparing different groups are
separate questions.
