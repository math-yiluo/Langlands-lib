# Finite averaging on a subgroup

`sphericalFiniteAverage P U` is the complex linear functional obtained by averaging over fixed representatives of $P/(P\cap U)$ in $P$, for any finite-index subgroup $U$ of the ambient group $G$. On all functions the definition uses a choice of representatives. It preserves constants and depends only on the restriction to $P$.

For normal $U$ and functions constant on left cosets of $U$, `reindex` proves invariance under every two-sided translation $p\mapsto gph$ mapping $P$ into itself. Indeed equality of the translated cosets gives $h^{-1}p^{-1}p'h\in U$, hence $p^{-1}p'\in U$. Thus the induced map on the finite quotient is injective and permutes the terms. This covers either translation by elements of $P$ and also conjugation by the ambient group if $P$ is normal.

The construction is a finite version of the left averaging in the Cartan eigenvalue comparison. With $P$ the kernel of reduction and $U$ the normal core of a Cartan stabilizer, `fiber` permits descent to the residue group. It applies right translation to the averaging variable in $p\mapsto f(pk)$. `left_symmetry` uses conjugation to retain any given left invariance of $f$.
