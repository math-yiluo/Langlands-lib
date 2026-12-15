# Frobenius determinant on one integral component

`frobeniusMatrix` records the coordinates of the images of basis vectors under a Witt Frobenius-semilinear map. For an injection between modules with bases indexed by the same finite type, `frobeniusMatrix_order` proves that the determinant is nonzero and its Witt order is the cokernel length, converted to an integer via `ENat.toNat`. The linear map with the same basis images becomes the given map after applying the Witt automorphism to source coordinates. This preserves injectivity and range, so `wittOrder_matrix_eq_index` applies.

In `CrystalPeriod`, `componentF` restricts Dieudonné Frobenius from the eigenspace at `c` to the eigenspace at `a` for an operator commuting with Frobenius, given that Witt Frobenius takes `c` to `a`. Frobenius is injective by the Verschiebung identity and freeness over the Witt ring. Thus a vector in its image belongs to the target eigenspace exactly when its preimage belongs to the source eigenspace.

Suppose the operator satisfies `QuadraticOperator` with roots `a,b`, and the dual action on the finite-dimensional Frobenius quotient has characteristic polynomial with the two reduced roots of exponents `m,n`. Then `componentF_length` gives cokernel length `m`. Indeed, the cokernel identifies with the image of the target eigenspace in the Frobenius quotient. Reduction onto the residue field preserves module length, and `DualReduction.image_finrank` computes its dimension. In equally indexed bases `componentF_order` therefore gives determinant order `m`.

This is a linear algebra step in the regular virtual comparison, derived from the Dieudonné identities and the integral index and residue image formulas.
