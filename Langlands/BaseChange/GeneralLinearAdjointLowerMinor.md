# Invertible projections of the matrix adjoint action

Let `F` be a field, `n` a natural number, and `g` an invertible `n × n`
matrix over `F`. Project the output of conjugation by `g` to the strictly
lower entries. The statement gives a permutation `w` of the input basis for
which the square matrix `adjointLowerMinor g w` of the restricted map has
nonzero determinant. The input indices of this restriction are
`(w⁻¹(i), w⁻¹(j))` for `j < i`.

The proof uses `fieldUpperBruhatFactorizationTheorem` to factor
`g = a w b`. The left upper triangular factor preserves the upper triangular
subspace. Its action on the quotient therefore factors off the projected
adjoint matrix of `g`. The permutation moves the chosen input entries to the
strictly lower entries in the output frame. The remaining factor is a principal
submatrix of conjugation by `b` in the matrix-unit basis. Its entries have the
form `b[i,k] b⁻¹[l,j]`. Ordering the pairs by first index increasing and
second index decreasing makes this matrix triangular. The diagonal entries
are products of nonzero triangular diagonal entries. The left factor has
the same argument with the identity permutation.
