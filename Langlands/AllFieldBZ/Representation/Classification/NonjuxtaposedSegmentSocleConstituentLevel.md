# Highest derivative of each constituent without juxtaposed endpoints

`nonjuxtaposedSegmentSocleConstituentLevel` computes the level of every
irreducible constituent of a product whose segments never begin immediately
after one another's ends. The proof chooses an irreducible subobject of a
constituent's nonzero highest derivative. Derivative exactness realizes this
subobject as a subquotient of the corresponding derivative of the product.
`SegmentProductDerivativeConstituentSupport.product_support_and_finiteLength`
computes its residual cuspidal support, with one Boolean choice per segment.
The containment given by `highestDerivativeSupportShift` lets
`NonjuxtaposedSegmentSupport.sum_orders_eq_sum_ranks` force every segment to
be shortened. The constituent's level is therefore the sum of the cuspidal
ranks.

`nonjuxtaposedSegmentSocleDerivativeStrictMono` applies this result to each
irreducible subquotient of a positive-rank product. The derivative at the
sum of the cuspidal ranks is nonzero on each such subquotient. The
finite-length comparison
`Langlands.Classification.NonjuxtaposedStrictMono.range_map_subtype_lt`
uses exactness to give strictly nested derivative images for every strict
containment of invariant subspaces.

The level calculation follows Proposition 4.3 and its proof in §4.5,
printed pp. 184–185 of Zelevinsky (1980), `zelevinsky-1980-induced-ii`,
SHA-256 `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
