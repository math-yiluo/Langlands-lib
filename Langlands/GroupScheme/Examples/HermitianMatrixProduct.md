# Products of Hermitian matrix groups

For a family of commutative rings with involution, `productInvolution` acts
componentwise on the coefficient ring product. `Form.project` sends a
nonsingular Hermitian form over this product to its form over one factor.

The equivalence `specialUnitaryPiEquiv` sends a determinant-one isometry to
its projections. In the reverse direction, the product description of
matrix units assembles the local invertible matrices into a single
invertible matrix over the product ring. Each projection preserves its
Gram matrix and has determinant one. Since the projections jointly
detect equality, the assembled matrix satisfies the two defining
equations.
