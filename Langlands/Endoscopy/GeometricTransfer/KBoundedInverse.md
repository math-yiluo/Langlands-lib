# Bounded recovery with redundant rows

The inverse coefficient in the regular inversion of Mœglin and Waldspurger, vol. 1, I.4.9 and I.4.13, contains the reciprocal of the number of rational classes. This module derives a bound suitable for varying the orbit and the selected submatrix in a fixed finite family of matching rows.

For a source column $q$, `HasShifts` asks for a common enumeration of the representatives containing $q$, together with the geometric orbit and separating character shifts of `OrbitRows`. The enumeration and the model of the full centralizer are local to this point. Each row must have one prescribed nonzero determinant root on its representatives.

`HasShifts.boundedInverse` obtains finiteness of the columns from the bijection with the class group, selects a square block by `Separates.block`, then sets the weight to zero on unused row indices. On an index $j$ selected for a block with $n$ columns, the weight is

$$w_j=[Z_q(\mathbb R):Z_q^\circ(\mathbb R)]\,n^{-1}\,r_j^{-1}\,\Delta_j(q)^{-1},$$

where the index is `columnIndex`, $r_j$ is the prescribed root and $\Delta_j(q)$ is `rowFactor`. The column $q$ ensures $n\ge 1$. The norm of the same product with $n^{-1}$ omitted, `inverseBound`, therefore bounds the norm of the weight in both cases.

The weights satisfy `Recovers` for every family of linear transfers matching the rows. Indeed, `KDiagram.enumerates` identifies each selected row's evaluation with the corresponding forward matrix entry. The left inverse identity of `FiniteBlock` recovers the requested column, and summing over all row indices gives the same result since all the additional weights vanish.
