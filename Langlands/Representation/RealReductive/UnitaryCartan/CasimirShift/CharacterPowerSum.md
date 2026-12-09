# The Jacobi–Trudi polynomial in power traces

`powerSumSubstitution` sends variable \(a\) to the power sum of degree
\(a+1\). Its image contains the elementary symmetric polynomials of
degrees at most \(n\). Induction using Mathlib's Newton identity proves
this by expressing the elementary symmetric polynomial of degree \(k\)
in terms of lower elementary symmetric polynomials and the first \(k\)
power sums. Division by \(k\) takes place in the complex coefficient
field. Mathlib's fundamental theorem of symmetric polynomials then gives
`exists_powerSumSubstitution`.

The complete homogeneous polynomials are symmetric, and permutation of
the variables commutes with the Jacobi–Trudi determinant. Consequently,
`exists_jacobiTrudi_powerSum` gives a polynomial in the first \(n\) power
sums for any integral weight. The same polynomial evaluates the matrix
Jacobi–Trudi determinant when its inputs are matrix power traces. To prove
this equality, enumerate the characteristic roots with multiplicity and
use `charpolyRev_eq_prod_roots`, `trace_pow_eq_sum_roots_charpoly_pow`, and
`matrixJacobiTrudi_eq_eval`.
