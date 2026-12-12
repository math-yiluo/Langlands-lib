# Finite reconstruction of exponential polynomials with holomorphic parameters

Fix finitely many distinct logarithmic frequencies and a common degree bound
for their coefficient polynomials. By uniqueness of the logarithmic polynomial
series, evaluations on a product of real half-lines separate these tuples of
polynomials. Their coefficient space is finite-dimensional, so
`exists_logarithmicPolynomialInterpolation` selects finitely many evaluations
with zero common kernel. A linear left inverse gives interpolation polynomials
with the same degree bound.

The function `logarithmicPolynomialReconstruction` uses these interpolation
polynomials to recover each coefficient from the samples. Evaluation of the
reconstructed polynomial at a fixed point is holomorphic wherever the samples
are holomorphic. If the original function has the specified exponential
polynomial representation on the real slice of an open parameter set,
`eqOn_logarithmicPolynomialReconstruction` extends that representation to the
entire connected complex domain. The proof first applies the real-slice identity
theorem in a ball and then uses analytic uniqueness on the domain.

The reconstruction is used to separate the finitely many central frequencies
in the passage from a chamber expansion to a standard face. This is a finite
interpolation argument for the coefficient comparison in Casselman and
Miličić, *Asymptotic behavior of matrix coefficients of admissible
representations*, Duke Mathematical Journal 49 (1982), §6.
