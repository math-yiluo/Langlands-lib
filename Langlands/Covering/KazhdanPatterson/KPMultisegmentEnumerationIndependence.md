# Independence of ordered products from the permitted enumeration

This module proves that ordered products of chosen segment representations
(`KPMultisegmentOrdering.IsProductOf`, in `KPMultisegmentSelectedProducts`) along two
allowed enumerations of the same segments are isomorphic, from four properties of
products that are stated here as hypotheses. It works for the covers `G s` of `GL_s(F)`
given by an arbitrary family of central two-cocycles `K s` twisted by
`determinantTwist H c`, and for an arbitrary coherent choice `R` of segment
representations (`KPSegmentRepresentationChoice.IsCoherent`). The declarations are in the
namespace `Langlands.KazhdanPatterson`.

The source is Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local field*,
Representation Theory 27 (2023), 1041–1087, Theorem 7.5: the products
`Z(Δ₁) × ⋯ × Z(Δ_k)` and `L(Δ₁) × ⋯ × L(Δ_k)` do not depend on the enumeration of the
multisegment as long as `Δᵢ` does not weakly precede `Δⱼ` for `i < j`. As in the linear
case, two such enumerations differ by exchanges of adjacent segments that are not weakly
linked, and such an exchange does not change the product by Proposition 7.4
(irreducibility of the product of two segment representations that are not weakly
linked), Proposition 5.2(5) (commutation of an irreducible product of two factors) and
Proposition 5.2(4) (associativity).

## The four properties

The statements are `Prop`-valued definitions for the family `G s` above. They are the
form in which the comparison below uses the corresponding results of the source. For
the family of `KPMultisegmentHilbertFamily` the module
`KPMultisegmentProductIndependence` derives each of them from the corresponding
statement of the Library (named in each item); this module does not prove them.

- `KPProductAssociativityProperty hn hA K H c D ε` (relation (5.3) of Proposition 5.2(4),
  for factors given up to isomorphism). Let `C` be a nonempty block shape of `r` and `S` a
  refinement of each block of `C` into a nonempty block shape
  (`Geometric.BlockRefinement`). Let `φ i l` be irreducible genuine representations of the
  covers of the refined blocks and `X i` irreducible genuine representations of the
  covers of the blocks of `C`. Let `τS i` be a metaplectic tensor product of `(φ i l)_l`
  along `S i` at some character `ωS i`, and let `τC` and `τB` be metaplectic tensor
  products of `(X i)_i` along `C` and of the concatenated family `(φ i l)_(i, l)` along
  `C.flatten S`, both at the same character `ω`. If every `X i` is isomorphic to the
  normalized induction of `τS i`, then the normalized inductions of `τC` and `τB` are
  isomorphic. For the Kazhdan–Patterson family this is the third assertion of
  `KPProductAssociativityStatement`.
- `KPOneBlockProductFor hn hA K H c D ε` (Remark 4.9, for a character equal to the
  central character). If `π` is an irreducible genuine representation of the cover of
  `GL_m(F)` with central character `ω` and `τ` is a metaplectic tensor product of the
  one-term family `(π)` along the one-block shape `oneBlock m` at `ω`, then the normalized
  induction of `τ` is isomorphic to `π`. For the Kazhdan–Patterson family this is
  `KPOneBlockProductStatement`.
- `KPProductCommutationProperty hn hA K H c D ε` (Proposition 5.2(5), stated for any
  number of factors). Let `π₁, …, π_k` be irreducible genuine representations of the
  covers of the blocks of a nonempty block shape `B`, and let `τ` and `τ'` be
  metaplectic tensor products of `(π₁, …, π_k)` along `B` and of `(π_k, …, π₁)` along the
  reversed shape `B.reverse`, at the same character `ω`. If the normalized induction of
  `τ` is irreducible, it is isomorphic to the normalized induction of `τ'`. For the
  Kazhdan–Patterson family this is `KPIrreducibleProductCommutationStatement`.
- `KPSegmentRepresentationChoice.HasIrreducibleUnlinkedPairs R` (Proposition 7.4,
  irreducibility assertion). For cuspidal segments `Δ₁`, `Δ₂` that are not weakly linked
  (`KPCuspidalSegment.IsWeaklyLinked`), representations `X₁`, `X₂` chosen by `R` for them,
  and any metaplectic tensor product `τ` of the pair `(X₁, X₂)` along the two-block shape
  `BlockShape.ofPair (deg Δ₁) (deg Δ₂)` of `N = deg Δ₁ + deg Δ₂`, at any character, the
  normalized induction of `τ` is irreducible. For the choices `Z(Δ)` and `L(Δ)` of the
  Kazhdan–Patterson family it comes from the first assertion of
  `KPTwoSegmentProductStatement`, the case of segments that are not weakly linked. That
  case says that the induced product `Π` of `Z(Δ₁)` and `Z(Δ₂)` is irreducible, which is
  the property for the socle choice `Z`, and that the induced product `Λ` of `L(Δ₁)` and
  `L(Δ₂)` is irreducible, which is the property for the cosocle choice `L`.

## Auxiliary statements

The theorems below assume, besides the properties they name, the hypotheses on the
pairing used throughout the Library (`H` skew, its radical the `n`-th powers, the
twisted cocycle equal to `torusPairing H c` on the diagonal torus) and `hcmp`: every
block Levi cocycle has comparison data with identity cochain.

- `KPGenuineSmoothRep.exists_heq_of_eq` and `KPGenuineSmoothRep.isIrreducible_of_heq`:
  a genuine representation of the cover of `GL_s(F)` is heterogeneously equal to one of
  the cover of `GL_r(F)` when `s = r`, and irreducibility passes along such an equality.
- `KPMultisegmentOrdering.IsProductOf.nonempty_iso`: in positive degree, two ordered
  products along the same enumeration at the same central character are isomorphic.
  Proof: their factors are chosen by `R`, hence blockwise weakly equivalent and
  irreducible, and `kpInduced_iso_of_weakBlockEquivalence` compares the inductions.
- `KPMultisegmentOrdering.exists_isProductOf_flatten_iff` (with
  `KPProductAssociativityProperty`): let `e i` be enumerations of the blocks of a shape
  `C` of `r > 0` whose ordered products `X i` (at characters `ωS i`) are irreducible.
  Every ordered product along the concatenation `flatten C e` at `ω` is isomorphic to
  the normalized induction of a metaplectic tensor product of the `X i` along `C` at
  `ω`, and every such induction is isomorphic to an ordered product along
  `flatten C e`. Proof: the scalar power values of `X i` are the products of those of
  its factors (`kpScalarPowerValue_eq_character` with
  `kpTensor_centralCharacter_values`; the private lemma
  `prod_kpScalarPowerValue_flatten` regroups the product over the concatenation). The
  character `ω` is a character of the center of the rank-`r` cover, while each `X i`
  keeps its own character `ωS i` on the center of the cover of its block. By the
  scalar-power identity, a genuine metaplectic tensor product along `C.flatten` of the
  fine factors with central character `ω` exists if and only if a genuine metaplectic
  tensor product along `C` of the whole family `(X i)` with the same central character
  `ω` exists. In each direction, `kpTensor_centralCharacter_values` gives the values of
  `ω` on the scalars from the given tensor product, and
  `exists_kpTensor_of_centralCharacter_values` constructs the other one. The fine
  factors of a given ordered product are first replaced by the factors of the `X i`,
  which are weakly equivalent to them since both are chosen by `R`
  (`IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences`). Associativity then
  identifies the two inductions.
- `KPMultisegmentOrdering.IsProductOf.exists_reverse` (with
  `KPProductCommutationProperty`): if an ordered product `X` along `d` is irreducible,
  the reversed enumeration `d.reverse` has an ordered product isomorphic to `X` at the
  same character. Proof: the reversed factors have the same product of scalar power
  values, so a tensor product of them at `ω` exists, and commutation compares the
  inductions.
- `KPMultisegmentOrdering.exists_isProductOf_of_length_eq_one` (with
  `KPOneBlockProductFor`): an enumeration with one segment has an irreducible
  ordered product, namely a chosen representation `X` of the segment at its central
  character (`exists_centralCharacter_of_irreducible_genuine`). Proof: the one-block
  property identifies `X` with the induction of a tensor product of `(X)` along
  `oneBlock r`, which equals the segment shape (`exists_kpTensor_of_shape_eq`).
- `KPMultisegmentOrdering.IsProductOf.isIrreducible_of_pair` (with
  `HasIrreducibleUnlinkedPairs`): an ordered product along an enumeration listing
  `[a, b]` with `a`, `b` not weakly linked is irreducible. Proof: the factors are
  transported to representations chosen for `a` and `b` (field `of_support_eq`), the
  segment shape equals `BlockShape.ofPair` (`exists_kpTensor_of_eq_ofPair`), and the
  property applies.
- `KPMultisegmentOrdering.exists_isProductOf_of_group`: a group of one segment, or of two
  segments not weakly linked, has an irreducible ordered product (the two previous
  items, with `exists_isProductOf`).
- `KPMultisegmentOrdering.IsProductOf.exists_swap` (all four properties): an ordered
  product along an enumeration listing `s ++ a :: b :: t`, with `a`, `b` not weakly
  linked, is isomorphic to an ordered product along an enumeration listing
  `s ++ b :: a :: t` at the same character. Proof: write the enumeration as
  `flatten C e` with groups `[a, b]` and singletons
  (`KPMultisegmentOrdering.exists_flatten_of_adjacent`). Each group has an irreducible
  product `X i`, and its reversed group has an isomorphic product `X' i`. By
  `exists_isProductOf_flatten_iff` the given product is an induction of a tensor product
  of the `X i`; this is also a tensor product of the weakly equivalent `X' i`, and
  `exists_isProductOf_flatten_iff` for the reversed groups turns its induction into an
  ordered product along the exchanged enumeration.
- `KPMultisegmentOrdering.exists_ofFn_eq_of_forall₂_support` and
  `KPMultisegmentOrdering.IsProductOf.of_forall₂_support`: replacing each segment of an
  enumeration by a segment with the same support gives an enumeration of the same total
  degree (degrees agree by `KPCuspidalSegment.degree_eq_of_support_eq`), with the same
  ordered products in positive degree (field `of_support_eq` and
  `exists_kpTensor_of_shape_eq`).

## Independence

`KPMultisegmentOrdering.IsProductOf.nonempty_iso_of_sameSegments` takes the four
properties, `hcmp`, the pairing hypotheses and

- `hlink`: for all cuspidal segments `a`, `b`, if `a` and `b` are weakly linked then `a`
  weakly precedes `b` or `b` weakly precedes `a` (`KPCuspidalSegment.WeaklyPrecedes`).

For enumerations `d`, `d'` of degree `r > 0` that are precedence ordered
(`IsPrecedenceOrdered`: no segment weakly precedes a later one) and have the same
segments (`KPMultisegment.SameSegments`, equality of the multisets of supports), any
ordered products `P` along `d` and `P'` along `d'` at the same character `ω` are
isomorphic.

Proof. `KPMultisegmentOrdering.exists_support_replacement_of_sameSegments` gives a list
`l`, obtained from the segments of `d` by keeping supports, from which the list of `d'` is
reachable by exchanges of adjacent segments neither of which weakly precedes the other
(`UnrelatedSwapReachable`). Replacing the segments of `d` gives an enumeration `d₁`
listing `l` with `P` as an ordered product. Along each exchange, `hlink` shows that the
two segments are not weakly linked, and `exists_swap` carries an ordered product
isomorphic to `P` to the exchanged enumeration. At the end the enumeration lists the
segments of `d'`, so it is `d'` (`ext_of_ofFn_eq`), and `IsProductOf.nonempty_iso`
compares its product with `P'`.
