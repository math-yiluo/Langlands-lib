# Entrywise covariance of restriction to a product Levi

`productLeviRestrictionMap_eval_entrywise` compares the restriction of
two normalized induced sections to the coarse Levi when they are
related by an entrywise automorphism and a coefficient intertwiner.
This is the restriction from normalized induction on the ambient
`GL_n` that induces `productLeviQuotientMap` in the Library's
product-Levi construction (`productLeviQuotientMap_mk` in
`Langlands.Representation.Geometric.ProductLeviSupportKernel`). The
general orbit filtration behind that construction is Bernstein and
Zelevinsky (1977), Theorem 5.2 (printed p. 460), which filters the
composite inside the group it is given.

The induction-in-stages formula computes the restricted value by
evaluating the original section at the block-diagonal matrix and
multiplying by the inverse positive half modulus. The entrywise
automorphism commutes with the block-diagonal embedding and preserves
that modulus. The coefficient intertwiner commutes with the scalar
factor by linearity.
