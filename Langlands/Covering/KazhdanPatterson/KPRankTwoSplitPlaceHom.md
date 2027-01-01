# Finite-place insertion in the determinant norm-one group

For a number field $F$ and a finite place $v$, `splitPlaceHom` sends a
matrix in $\mathrm{GL}_2(F_v)$ to its single-place adelic inclusion divided
by the positive central section of its determinant norm. `splitPlaceHom_apply`
identifies this homomorphism with the norm-one component in the coordinates
used for spherical insertion.

For $k$ in the standard adelic compact, `splitPlaceHom_compact` realizes
conjugation $x\mapsto k^{-1}xk$ on this image by conjugating the input with
the inverse of the component of $k$ at $v$. Indeed this holds in each
projection before normalization, and normalization fixes the norm-one group.

`splitPlaceHom_shear` sends an upper unitriangular matrix to the shear of
`splitPlaceAdele`, the adele supported at $v$ with the given upper entry.
The proof computes the four entries before normalization and uses determinant
one. For a diagonal input, `sectionPlace_diagonal` inserts the local units
as idèles. The central normalization multiplies both by a common idèle as
shown in `splitPlaceHom_diagonal`. Thus `splitPlaceTorus` takes values in the
ordinary norm-one diagonal subgroup. These formulas give the matrix operations
for translating the adelic Abel kernel by a spherical coset representative.
