# Density of real polynomial Gaussian rows

For every real row space `Fin (r + 1) → ℝ` and each fixed `b > 0`, `realPolynomialGaussianRowsDense` proves density of the rows `x ↦ p(x) exp(-b ∑ i, xᵢ²)` in the Schwartz topology, with `p` a complex coordinate polynomial.

The continuous linear equivalence from real Euclidean coordinates to the row space induces a continuous pullback on Schwartz functions by composition with its inverse. Composition with the forward equivalence gives a preimage of every Schwartz row. The pullback therefore sends the dense Euclidean polynomial Gaussian family to a dense set. Its coordinate functions are unchanged, and the squared Euclidean norm becomes the sum of the squares of the row entries.

This is the row-coordinate form of `polynomialGaussianDense`. At `b = π` it applies to the standard real polynomial Gaussian tests of Jacquet, *Archimedean Rankin–Selberg Integrals* (2009), author-posted p. 10, Proposition 8.1, pp. 60–61, and §15, pp. 108–109. The source is registered as `jacquet-2009-archimedean-rankin-selberg`, SHA-256 `7a11766eadf25fb7452ce7faa193469791796f572fc654c8fe90a8608bb46afe`.
