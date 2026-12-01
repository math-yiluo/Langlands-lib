# The Weyl discriminant in split coordinates

`weylDiscriminant_baseChange` identifies the Weyl discriminant after a field
extension with the scalar extension of the original coefficient. The matrix
entries of the adjoint defect in the matrix-unit basis are products of entries
of the group element and its inverse, minus the identity matrix. Applying the
field inclusion to these entries commutes with taking the characteristic
polynomial and extracting its coefficient of degree `n`.

For a diagonal matrix with unit entries `a i`, the same matrix-unit basis
diagonalizes the adjoint defect. On entry `(i, j)` the eigenvalue is
`a i / a j - 1`. The diagonal matrix units contribute `X ^ n` to the
characteristic polynomial. Evaluating the remaining product at zero gives
the formula `weylDiscriminant_diagonalUnits` in [Weyl discriminant and eigenvalues](WeylDiscriminantEigenvalues.md). Its off-diagonal index set consists of the ordered pairs of distinct indices.

`GeneralLinearSplitWeylDiscriminantStatement` and its proof
`generalLinearSplitWeylDiscriminant` use a normed field and assume all the
`a i` have the same norm. Then the norm of `a i / a j - 1` is unchanged on
swapping the indices. In any permuted ordering, the product over all distinct
indices is the square of the nonnegative product over the strictly lower
entries. Taking the real square root gives the stated formula.

These formulas derive from the determinant of the adjoint action minus the
identity on the quotient by the torus Lie algebra, as used by Clozel,
*Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group* (1991), printed p. 105 (PDF p. 116), before Corollary 2 to Theorem 2.
