# Matrix-entry tests for one restricted block group

`IntegralBlockOrbit.matrixEquiv` reads points over an algebra $k$ of the restricted ambient group as matrix similitudes with entries in $(R\otimes_A k)\otimes_R E_w$ and multiplier in $(R\otimes_A k)^\times$. It composes the point comparison for restriction of scalars with the affine matrix comparison for a block pattern.

`triangular_entries` characterizes the image of the triangular group by vanishing below the diagonal. Entries outside a block already vanish in the ambient group. `diagonal_entries` characterizes the image of the diagonal group by vanishing off the diagonal. `unitriangular_entries` asks for vanishing below the diagonal, diagonal entries equal to one, and multiplier equal to one.

The proof uses the image comparisons in `IntegralBlockOrbitPoints` and the affine support and kernel criteria in `BlockAffineMatrixPoints`. Inclusion of triangular matrices into block matrices preserves each entry and the multiplier. Thus the image of a composite through the triangular group is cut out by triangularity together with the corresponding condition on those same coordinates. In the diagonal case the off-diagonal vanishing already implies triangularity.
