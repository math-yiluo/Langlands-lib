# Orders of the rational gamma factors at the spectral origin

`orderAtZero` is the difference of the trailing degrees of the reduced numerator and
denominator. `orderAtZero_mul` clears the denominators and uses additivity of trailing degree
under polynomial multiplication. This gives `orderAtZero_prod` by induction on the finite set.

For `D ≠ 0`, `orderAtZero_rationalGammaExpression` computes the order of
`c X^m P(X) / D(δ / X)` when `P(0) = 1`. The numerator polynomial contributes zero to the order.
For the denominator, substitute `δ X` into `D`, reverse the resulting polynomial, and divide by
`X` to the degree of `D`. Reversal has nonzero constant coefficient, so the order of the
reflected expression is the negative of that degree. The order of the gamma factor is therefore
`m + deg D`. The rational expression is the Godement–Jacquet normalization of Theorem 3.3,
with the reflection variable `X = q^(-s)` used in `rationalGammaExpression`.
