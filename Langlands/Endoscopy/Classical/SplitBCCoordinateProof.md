# Adjacent coordinates in split types B and C

`Langlands.Endoscopy.SplitBC.coordinateStatement` proves
[`CoordinateStatement`](SplitBCStatement.md) for both families over every
characteristic-zero field $F$. Use zero-based indices, with $d=2n$ for
$\mathrm{Sp}_{2n}$ and $d=2n+1$ for $\mathrm{SO}_{2n+1}$. For $0\le i<n$
the coordinate and its product law are

$$c_i(u)=u_{i,i+1},\qquad c_i(uv)=c_i(u)+c_i(v).$$

In `coordinate_toAdd`, rank zero has no index $i$. In positive rank, splitting
on the family makes the dimension a successor in Lean. The definition of
`coordinate` then reduces to the restriction of `UpperUnipotent.adjacentEntry`
with row `i.val` and column `i.val + 1`. The homomorphism law `map_mul`
becomes addition after applying `toAdd` to the values in `Multiplicative F`.
The [GL proof](../../Group/GL/UpperUnipotent.md) uses upper triangularity to
reduce the product entry to the indices $i$ and $i+1$, where the diagonal
factors are one.

For a simple root $j$, `rootVector_adjacent` first evaluates the matrix unit
$E_{j,j+1}$ at $(i,i+1)$, obtaining $\delta_{ij}$. The reflected unit has
row $d-2-j$. This is at least $n$ in odd dimension since $j\le n-1$. In
even dimension the reflected unit occurs only when $j\le n-2$, again giving
row at least $n$. Thus it contributes zero in every selected row.

In `rootMatrix_adjacent` the identity matrix vanishes at $(i,i+1)$, so the
linear term gives $\delta_{ij}x$. Only the last odd orthogonal root has a
quadratic correction, $-(x^2/2)E_{n-1,n+1}$. Its column $n+1$ exceeds every
selected column $i+1\le n$. Consequently

$$\texttt{rootMatrix}(b,j,x)_{i,i+1}=\delta_{ij}x.$$

This computation evaluates the [matrix polynomials](SplitBC.md) directly,
without any hypothesis about their group laws or membership in the group.
The coordinate formulas follow from the simple root vectors of AGIKMS,
`agikms-2410-13504-v3-pdf`, Appendix A.3, pp. 140–141, in the splitting
convention of §1.2, pp. 16–17. The PDF has SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
