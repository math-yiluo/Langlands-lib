# The scale of a diagonal root on block parameters

For a field $F$ in `Type`, take the diagonal torus of $\mathrm{GL}_n$ and
a bilinear form $Q$ on its real character space. `diagonalRootScale` is
$Q(\beta,\beta)/2$, with the integral character $\beta$ viewed in that
space. Suppose $Q$ is a Weyl-invariant inner product and
$\beta=e_r-e_s$ with $r\ne s$. Then `diagonalRootScale_pos` proves the
scale is positive. For a block shape $B$ and real block parameters $x_j$,
`diagonalForm_blocks_root` gives

$$Q\left(\sum_j x_j\otimes\det_j,1\otimes\beta\right)
  = (x_{B(r)}-x_{B(s)})\,Q(\beta,\beta)/2,$$

where $B(r)$ denotes `B.coordinateBlock r` and $\det_j$ denotes
`diagonalBlockCharacter F B j`.

This is the reflection argument for the coroot formula, specialized to the
explicit permutation action on the general linear group. Pairing with the
cocharacter of weight one at $r$ and zero elsewhere detects the nonzero
root. The normalizer of the transposition of $r,s$ acts by the permutation
on the character lattice by `weylAction_permNormalizer`. By
`sub_smul_rootCoord` it sends $\chi$ to
$\chi-(\chi_r-\chi_s)\beta$ and sends $\beta$ to $-\beta$.
Expanding invariance on this pair gives `diagonalForm_root`. Linearity
and `characterCoordEquiv_diagonalBlockCharacter` yield the block formula,
including zero when both indices lie in the same block.
