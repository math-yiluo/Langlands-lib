# Factoring the determinant by weight

`Langlands.RealReductive.splitFrameJacobian` proves `SplitFrameJacobianStatement`.

To construct the new basis, take the indicated vectors and pair them with the negative and positive coordinate forms of the old basis, followed by the coordinate forms of the new zero-weight basis composed with projection to weight zero. This pairing gives the identity matrix and proves linear independence. Each old basis vector occurs in the enumeration or expands in the zero-weight basis, proving spanning. The negative coordinate forms in the new ordering agree with their original counterparts.

The prescribed negative rows vanish on all remaining columns, so the determinant factors into two principal blocks. In the new basis $1+(J-1)P$ has the same negative block and has identity columns elsewhere. This identifies the first factor with the required principal minor.

In the second factor replace the rows and columns belonging to the zero weights by diagonal entries alone. The determinant expansion is unchanged term by term. A permutation moving one such index gives a zero factor in the original matrix, either in the moved column or in the inverse image of the moved row. It also gives zero in the replacement. Permutations fixing all these indices select identical entries. The replacement is block diagonal, giving the positive determinant and the diagonal product.
