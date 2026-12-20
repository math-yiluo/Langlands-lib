# Block diagonal transfer of the finite coordinates

## The map on the ambient groups

For a group $\Gamma$ and character $\lambda\colon\Gamma\to\mathbb C^\times$,
`standardMap` sends

$$
 ((g,h),t) \longmapsto
 \left(\begin{pmatrix}g&0\\0&\lambda(t)h\end{pmatrix},t\right)
$$

from $(\mathrm{GL}_m(\mathbb C)\times\mathrm{GL}_n(\mathbb C))\times\Gamma$
to $\mathrm{GL}_{m+n}(\mathbb C)\times\Gamma$. It is a homomorphism by
centrality of scalar matrices. The retained source element determines
the scalar, so equality of the two diagonal blocks recovers both input
matrices. This proves injectivity. For a continuous character the map is
continuous by the continuity of `GeneralLinear.blockSumContinuous`,
scalar matrices and matrix multiplication.

The map expresses the standard representation convention of
`ProductGlobalization` at the level of the ambient linear groups. An
identification with an embedding of pinned L-groups requires further
data.

## Matrix equality

Take $\Gamma$ to be the local Weil–Deligne source and $\lambda$ the
pullback `onSource e η` of a local character $\eta$. For diagonal
parameters the resulting matrix is diagonal with the left characters
followed by the right characters multiplied by $\eta$. This follows
from `standardMap_blocks` and multiplication of diagonal matrices.

`CM.rowOrder` first splits the concatenated list into the left and right
lists, uses any chosen enumerations of `SIndex` and `OIndex`, then
reunites these complementary sets of rows by `joinIndex`. Each resulting
index records its original row and its position within that row.

`CM.Family.transfer` takes the left characters `sChar` and any right
characters $\beta_j$ satisfying $\eta\beta_j=\mathrm{oChar}_j$.
It proves equality of the standard image matrix with the direct sum of
the original `diagonalRep` matrices after reindexing by `rowOrder`.
The proof uses `Matrix.blockDiagonal'_diagonal` and checks each of the
two sets of coordinates. The condition on $\beta$ holds for the trivial
twist and `oChar`, and for the product determinant and `spChar` by
`Family.embed_spChar`. No distinctness of the characters is needed.
