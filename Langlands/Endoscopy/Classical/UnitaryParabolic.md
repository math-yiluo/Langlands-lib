# Standard flags for the signed unitary group

`Langlands.Endoscopy.QuasiSplitUnitary.groupOf σ d` is the group of matrices over a field $L$ with

$$g^t J\sigma(g)=J,\qquad J_{ij}=(-1)^i [j=d-1-i]$$

in zero-based indices. Here $\sigma$ is an automorphism of $L$ over $K$. The group is defined by `UnitaryGroup.ofForm` with `Shimura.KottwitzDual.signedAntidiagonal`. For $\sigma^2=1$, `mem_groupOf_iff_conjTranspose` applies $\sigma$ to the equation and gives exactly ${}^t\overline g J g=J$. For a quadratic field extension the intended automorphism is its nonidentity element. There is no determinant restriction, coordinate change or rescaling of the middle coordinates. The form is symmetric under transposition in odd dimension and skew in even dimension, as is seen by comparing the exponents $i$ and $d-1-i$. Both have $J^{-1}=J^t$.

## Fixed points and blocks

`mem_groupOf_iff_fixed` rewrites the equation as $g^tJ=J\sigma(g)^{-1}$ and transposes it to identify the group with the fixed points of `glTwist`. Its entry at $(i,j)$ is

$$(-1)^{i+j}\sigma((g^{-1})_{\bar j,\bar i}),\qquad \bar i=d-1-i.$$

For a monotone label function with opposite labels on mirror positions, this formula preserves the block diagonal subgroup, the upper block parabolic and both block unitriangular radicals. In each pair $M,N$ and $P,\bar N$ the two subgroups of the ambient general linear group intersect trivially. Uniqueness of a product decomposition thus forces both factors of a fixed product to be fixed (`fixedLeviFactors`, `fixedCellFactors`). `semidirect` restricts the ambient block decomposition to the unitary group via `CellCriteria.semidirect_comap`.

## Flags

For indexing only, `SplitBC.size b n` is $2n$ for `b = .sp` and $2n+1$ for `b = .oddSO`. `EvenOrthogonal.Cuts n` records any subset of the dimensions $1,\ldots,n$, including the empty subset. `SplitBC.flag b n L k` is the span of the first $k$ columns of the identity. `flag_isotropic` pairs two vectors supported there by the form and shows each term vanishes when $k\le n$. This statement uses the support characterization `SplitBC.LeviBlocks.mem_flag_iff`.

`flagStabilizer_iff` equates membership in the upper block subgroup for `SplitBC.cutLabel b c` with stabilization of these spaces by the matrix acting on column vectors. `flag_map_eq_iff` and `flag_map_le_iff` translate stabilization into zeros of both the matrix and its inverse. The initial spaces force every required zero in columns before the last cut. For the remaining columns, a forbidden entry has a mirror-transpose position in those first columns. The fixed-point formula then uses the inverse matrix zeros. This argument also covers an empty middle block.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§1.1–1.2 pp. 16–17 and A.3 p. 142, unitary groups (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). The fixed-point, block and flag calculations derive the matrix description for these conventions. The algebraic arguments allow any involution, without a local field hypothesis.
