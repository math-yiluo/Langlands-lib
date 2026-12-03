# The irreducible socle of a precedence-ordered segment product

`orderedSegmentProductSocle` proves `OrderedSegmentProductSocleStatement`
for every nonarchimedean local field package and its topological data.
It applies `orderedSegmentProductSocle_of_derivatives` with the published
`segmentSocleProductHomogeneity` and `segmentSocleProductHighestDerivative`.
The conclusion is an irreducible smooth representation with an injective
intertwiner into the actual normalized product. Every irreducible
embedding into that product has the same invariant image.

## Rank induction

At rank zero, `SegmentProductRankZero.zeroDatumLineEquiv` identifies the
carrier of the empty product with the complex line. The line
representation is irreducible and the identity realizes its socle.

At positive rank \(n\), `nonempty_unitaryAdditiveCharacter` supplies a
continuous nontrivial unitary additive character of the field. The
induction proves strong indecomposability, meaning any two nonzero
invariant subspaces have nonzero intersection. Let \(k\) be the sum of
the cuspidal ranks of the segments. The degree sum gives \(k\le n\), and
the product has at least one segment so \(k>0\). The derivative formula
identifies the order-\(k\) derivative with a product at rank \(n-k\).
Its segment list deletes the last member of each segment and discards
empty truncations. `precedenceOrderedList_filterMap_lower` preserves the
precedence order along this operation, using `cuspidalIntegralTwistFreeness`
and the interval description of precedence. Thus induction gives strong
indecomposability of the truncated product. The derivative isomorphism
transports the intersection property by inducing an order isomorphism
between the invariant-subspace lattices.

`segmentSocleProduct_nontrivial` gives nonvanishing of the truncated
product using irreducibility of its blocks and
`ProductVanishing.nontrivial_normalizedProduct`, or the scalar line for
an empty product. `RestrictionBridge.generalLinearDerivative_succ_obj_eq`
identifies each positive-order derivative with the corresponding
derivative of the mirabolic restriction. Nonvanishing at \(k\) and
vanishing above \(k\) give the restriction level \(k\).
`precedenceOrdered_endpointSeparated` gives the endpoint hypothesis of
the homogeneity theorem. The exactness argument in
`generalLinear_stronglyIndecomposable_of_highestDerivative` then
transfers strong indecomposability to the full product.

`irreducibleProductFiniteLength` makes the positive-rank product
Artinian, since its blocks are irreducible.
`strongIndecomposabilitySocle` supplies an actual smooth irreducible
socle. Its uniqueness as an invariant image follows from the
intersection property.

## Source

Zelevinsky (1980), Theorem 6.1(a) and its derivation from Theorem 6.2,
printed p. 188. Section 5.4 gives the strong indecomposability criterion,
and §§6.5–6.6, printed p. 189, specify the rank-zero representation and
the highest derivative formula. The retained source is
`zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
[Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)
