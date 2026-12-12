# The positive cone of a linear real reductive group

`RealReductiveGroup.PositiveCone` consists of the positive definite matrices
in the group's regular matrix image. The distance is
$\|\log(A^{-1/2}BA^{-1/2})\|_F$. The regular realization uses a basis
orthonormal for the involution trace form, so the Frobenius norm is the
matrix trace norm for this realization. `RealReductiveGroup.positiveCone_range_unit`
identifies the matrices of the cone with the products $gg^\dagger$ in this
realization, where the transpose represents $\dagger$.

The regular matrix image is closed, is stable under transpose, and
contains the real powers of each of its positive definite elements.
Completeness follows from closedness and continuity of the matrix-unit map.
Power closure keeps the positive-power segments in the image, so
`RealReductiveGroup.positiveCone_isNonpositivelyCurved` applies the ambient
semi-parallelogram inequality to their midpoints.
The polar argument underlying the power closure is in Wallach,
*Real Reductive Groups I*, §2.1.5, printed p. 44.

The `MulAction` of $G$ is induced by its regular matrix realization and
acts by $g\cdot A=gAg^\dagger$.
`RealReductiveGroup.positiveCone_isometry_smul` proves that every group
element acts by an isometry using congruence invariance of the distance.
