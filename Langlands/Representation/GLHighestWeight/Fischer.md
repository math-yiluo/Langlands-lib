# Fischer form on the matrix polynomials

`fischer` pairs two polynomials by summing
\(\alpha!\,p_\alpha q_\alpha\) over their common monomials. The factorial
weight gives `fischer_X_mul` and `fischer_pderiv`, the adjointness of
multiplication by a variable and differentiation in that variable. Hence
`fischer_der` pairs the right translation derivation \(D_Z\) with the
derivation \(D_{Z^{\mathsf T}}\). The proof expands \(D_Z\) in the matrix
entries and interchanges the row and column indices for the transpose.

Over an ordered field the form pairs a polynomial with itself by summing
nonnegative weighted squares. Each \(\alpha!\) is positive, which yields
`eq_zero_of_fischer_self`. Positivity over the rationals will give an invertible
Gram matrix for the finite-dimensional Lie span.
