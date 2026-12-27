# Geometric pullback of the ordinary cap pairing

For bounded constructible complexes of modules over the condensed algebraic closure of the coefficient field, `derivedCap.ordinaryProduct` is the derived cross product on ordinary cohomology sheaves. This comparison is used for localizing the action in Ngô, §§7.4.6–7.4.9 and Proposition 7.7.4.

For a morphism of Noetherian schemes, `ordinaryProduct_pull` gives the square comparing this product on the two bases. One path uses the comparison from pullback of ordinary cohomology to ordinary cohomology of pullback on each factor, then the cross product and the derived tensor comparison. The other uses the tensor comparison for module pullback and the pullback of the original cross product, then the cohomology comparison on the tensor product.

The proof first identifies the monoidal structure defined from the internal adjunction with the geometric one by `totalInternalOplax_eq` and injectivity of passage to the oplax structure. The counit square `leftDerivedUpperStarTensor_laxSquare` on homotopy classes of cochain complexes then supplies the hypothesis of `CapDerived.left_map_product`. Naturality of the ordinary cohomology comparison for the action morphism in degree $m-1$ gives `preservesPairing` from the square in bidegree $(-1,m)$. Compatibility of geometric fibre identifications with elementary tensors is a separate issue.
