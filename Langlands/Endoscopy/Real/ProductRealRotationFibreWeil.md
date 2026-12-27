# Two orthogonal blocks over a real Weil element

For a family of $r$ planes and a Weil element $w$, `axisFibre` consists of isometries with determinant $\operatorname{realMark}((-1)^r)(w)$. The two blocks of a sign assignment $u$ have their own ranks. `blockFibre u w` assembles the two fibres over the same $w$. The construction permits either rank to be zero.

`mem_blockFibre_iff` gives a test using the ambient matrix. It must commute with the sign matrix, preserve the form and have the prescribed determinants on the extracted blocks. This follows by reassembling the blocks and testing the two isometry equations. The fibres multiply over multiplication in the Weil group. For a matrix in the fibre over $w$, an inverse isometry commutes with the same sign matrix. Extraction gives inverse matrices on the blocks, hence the reciprocal determinants required over $w^{-1}$.

`blockFibre_one` identifies the fibre over the identity with the identity component of `signGroup u` via `signGroup_component`. Each normalized `weilAction b w` belongs to the fibre over $w$ by the common assembly and determinant formulas. Multiplication by the action at $w^{-1}$ and then at $w$ shows that the fibre is the right translate of the identity component by `weilAction b w`. In particular it is connected in the ordinary topology on complex matrices.
