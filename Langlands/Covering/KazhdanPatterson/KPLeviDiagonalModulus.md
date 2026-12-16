# Diagonal half modulus and Levi blocks

For a tuple in a commutative group, `kpUpperQuotients` forms the product of the quotients $x_a/x_b$ for $a<b$. Write $X_i$ for the product of the entries in block $i$ and $s_i$ for its size. Then `kpUpperQuotients_blocks` is the factorization

$$
\prod_{a<b} x_a/x_b =
  \left(\prod_i \prod_{a<b\text{ in block }i} x_a/x_b\right)
  \prod_{i<j} X_i^{s_j}/X_j^{s_i}.
$$

Reindex both products by the block index equivalence. For two equal blocks, strict monotonicity identifies the root order within the block. For two distinct blocks, their order determines every comparison between their entries. The product on each rectangle of ordered blocks gives the indicated powers by counting rows and columns.

Apply the formula to normalized absolute values of diagonal entries. The singleton modulus formula and the homomorphism `kpComplexHalf` taking the positive square root into the complex numbers give `kpDiagonalHalfModulus_blocks`. The cross terms are the linear Levi half modulus because the determinant of a diagonal matrix is the product of its entries.

`kpDiagonalHalfModulus_single` specializes to a diagonal supported at one coordinate. The restriction to each other block is the identity. `CoverSphericalModel.latticeModulus_basis` uses the lattice normalization for a uniformizer of order one to identify precisely this diagonal factor at a lattice generator, with the uniformizer raised to the covering degree.
