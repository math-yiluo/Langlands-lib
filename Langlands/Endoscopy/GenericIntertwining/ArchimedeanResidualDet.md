# The determinant test on a split residual plane

`SplitIsometry` is the column pairing identity for the symmetric
antidiagonal matrix. `splitIsometry_of_form` expands its matrix equation
using `transpose_mul_monomial_mul_apply`, and `splitIsometry_evenO`
specializes it to the split full orthogonal group.

For the split case of the orthogonal parabolics in AGIKMS §§1.1–1.3,
`ResidualPlane.preservesAxes_iff_det` shows that a block diagonal
isometry preserves the two middle axes precisely when it has determinant
one. The argument extends the paired determinant calculation of
`TitsEvenClassification` to a grading with two zero labels. Take all
positive labels and one of the two zero axes. Reversal identifies this
half with its complement. If the chosen axis is preserved, the matrix
is triangular for this decomposition. The isometry equation gives
$B^t A=1$ for the two diagonal blocks after identifying the indices by
reversal. Their determinants therefore multiply to one.

If the crossed entry in the chosen column is nonzero, the isotropy of
that column forces its diagonal entry to vanish. Swapping the two rows
then preserves the axis and the isometry equation while negating the
determinant. This excludes a crossed entry at determinant one. Applying
the argument with both choices gives the claimed equivalence.

For a flag pair with this group equation and the corresponding form Lie
equation, `mem_levi_iff_det` combines the equivalence with the extra
split direction from `ArchimedeanResidualPlane`. Levi membership means
block diagonality and determinant one. `mem_induction_iff_det` gives
block upper triangularity and determinant one for MAN, since the block
diagonal projection in `ArchimedeanFlagInduction` preserves the determinant
of a block upper triangular matrix and belongs to the group.
