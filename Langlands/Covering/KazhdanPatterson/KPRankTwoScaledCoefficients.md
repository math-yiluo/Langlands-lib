# Integrating mixed coefficients in a chosen Hilbert basis

`scaledCoefficientPair` takes the product of a coefficient and the complex
conjugate of another, divided by the square of their common real scale.
`cutoff_of_scaledCoefficients` applies to rows in a Hilbert-valued $L^2$
space over a spectral variable. The rows depend on a test and a base
point. The hypotheses identify the coefficients almost everywhere for
each base point, require jointly measurable scalar representatives and
identify the integrated mixed pairing on measurable base sets. Each
self-pairing has an integrable base density.

Parseval's identity gives a summable series for the pointwise inner
product almost everywhere, since a countable basis allows the coefficient
identities to be used simultaneously. The inner product of two rows is
integrable in the spectral variable by the $L^2$ bound. For each test
this supplies `DiagonalControl` using its given base density. A mixed
term is bounded in norm by the sum of the corresponding two diagonal
terms. Applying `diagonal_interchange` proves absolute convergence of
the sum of integrals, integrability of each product and the pairing
formula with the base integration first. The result applies directly
to a measure restricted to a compact cutoff.
