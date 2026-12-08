# The quotient of a reversed product of linked segment socles

Module `Langlands.Covering.KazhdanPatterson.KPSegmentLinkedSocleQuotient`.

`KPSegmentSocleContragredientFor` is the socle part of the segment
contragredient formulas. It identifies the smooth dual of \(Z(A)\) with
the segment socle for the dual segment, with the coefficient character
and central character inverted.
`KPSegmentSocleContragredientFor.of_formulas` extracts this part from
`KPSegmentContragredientFormulas`.

`IsKPPairProduct.contragredient` dualizes a product of two admissible
irreducible factors, preserving their block order and inverting both
characters. It also gives admissibility of the product.

Suppose \(A\) precedes \(B\). For nonempty intersection,
`KPProductCalculus.isIrreducibleHead_of_reversed_precedes_of_overlap`
identifies \(Z(J)\times Z(U)\) as the irreducible head of
\(Z(B)\times Z(A)\), where \(J\) and \(U\) have the intersection and
union supports. The two products have the same outer character.
For disjoint supports,
`KPProductCalculus.isIrreducibleHead_of_reversed_precedes_of_inter_eq_empty`
gives \(Z(U)\) at the product character, transported along the equality
between the degree of \(U\) and the total product degree. The theorems use
segment socle duality and the hypotheses of the corresponding socle
formula for the inverse coefficient character.

Smooth duality reverses precedence, so the dual of the reverse product
has its factors in precedence order. On the supports of cuspidal segments
the map on ranked isomorphism classes induced by duality is injective by
the admissible bidual isomorphism. It therefore takes the intersection to
the intersection of the dual supports. It takes the union to the union
of the dual supports by the image-of-union identity. The proofs apply
the socle formula to the dual product, then use admissible duality and
the bidual isomorphisms to obtain the irreducible head. In the disjoint
case, equality elimination transports both central character inversion
and duality through the degree equality.

The quotient calculation follows from the duality of products and segment
socles in Kaplan, Lapid and Zou, Proposition 5.2(2), p. 1069, and Proposition
7.2, p. 1082, applied to the socle formula of Proposition 7.4, p. 1083.
[Kaplan, Lapid and Zou](https://doi.org/10.1090/ert/659)
