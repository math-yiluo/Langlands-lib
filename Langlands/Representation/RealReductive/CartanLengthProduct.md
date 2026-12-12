# The Cartan length of a product

`cartanMatrixRadius g` is the maximum of one and the operator norms of
the matrices of `g` and `g⁻¹` in the faithful matrix realization of
`CartanLengthConjugation`. Submultiplicativity of the operator norm and
reversal of the factors in the inverse give `cartanMatrixRadius_mul_le`.

For a polar factorization `g = k exp X`, the compact factor acts
unitarily. The real spectrum of the matrix `ρ X` shows that the
maximum of one and the two exponential norms is `exp ‖ρ X‖`.
The comparison of `‖ρ X‖` with the Cartan length of `exp X` bounds
the logarithm of the radius in both directions. Combining this
comparison with submultiplicativity gives a constant `L > 0`
depending only on the group such that `σ(g h) ≤ L (σ(g) + σ(h))`.
The length comparison uses the same matrix realization and norm
estimates as `CartanLengthConjugation`. Its conjugacy estimate follows
the argument of Wallach, *Real Reductive Groups I* (1988),
Corollary 8.6.3, printed p. 322.
