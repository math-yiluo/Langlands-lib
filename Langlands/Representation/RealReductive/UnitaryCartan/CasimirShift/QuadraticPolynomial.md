# The chain rule for quadratic differential operators on polynomials

Let \(D_d\) be finitely many derivations of a commutative \(k\)-algebra,
with coefficients \(w_d\) in that algebra. `quadraticDerivation` is the
operator \(\sum_d w_d D_d^2\), with coefficients multiplying the outputs of
the squares.

For a polynomial \(P\) evaluated at inputs \(x_a\),
`derivation_aeval_eq_sum` proves that its derivative is
\(\sum_a (\partial_a P)(x)D(x_a)\). The proof uses induction on the
polynomial, applying the Leibniz and partial derivative rules in the
multiplication-by-a-variable case.

Applying the first derivative formula twice gives a sum involving the
operator on each input \(x_a\) and a sum involving products of their first
derivatives. `sum_weighted_derivation_sq_aeval` obtains this formula by
interchanging the finite sums. `sum_weighted_derivation_aeval_mul` gives
the corresponding expansion for the weighted product of first derivatives
when one input is a polynomial evaluation.
