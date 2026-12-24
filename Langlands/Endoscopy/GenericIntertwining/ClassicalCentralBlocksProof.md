# Proof of the signed block test

`CentralBlocks.block_mem` uses the fact that the definition of $b_i$
preserves every equality and every opposite equality between coordinate
functions. The diagram acts by signed permutation, so $b_i$ is fixed.
Apply `Coroot.positive_iff` to each positive Levi coroot. A difference
gives equality of coordinates, a sum gives opposition, and a doubled
axis or an axis forces the coordinate to vanish. Each equation holds on
$b_i$, proving membership in the split central lattice.

For `CentralBlocks.generate` induct on the size of the support of $x$
in that lattice. If $x\ne0$, choose $i$ with $x_i\ne0$. Then $f_i$ is
nonzero and cannot equal its negative, so $b_i(i)=1$. At any $j$ with
$x_j=0$, evaluation on $x$ rules out both $f_j=f_i$ and $f_j=-f_i$.
Consequently $x-x_i b_i$ belongs to the lattice and has strictly smaller
support. Add back the integral multiple of $b_i$ after applying induction.

`CentralBlocks.eval_add` reads the chosen cocharacters in the matrix frame.
Their exponents add at each coordinate, including the reversed coordinates
and the possible middle coordinate. Diagonal matrix multiplication and
faithfulness prove that evaluation at a fixed unit takes sums to products.
This gives `CentralBlocks.evaluation` as an additive homomorphism into the
additive notation for the Levi group.

For `classicalCentralBlocks`, form the subgroup of the split central lattice
where the representation acts by the specified scalar. The sum law follows
by composing the two operators. For negation, apply the product with the
inverse and cancel the nonzero scalar. Faithfulness identifies the given
block matrices with evaluations of their signed blocks. Vanishing coordinate
functions give zero blocks and require no hypothesis. The image of this
subgroup under lattice inclusion therefore contains every block. Generation
and injectivity of inclusion give the comparison for all cocharacters.
