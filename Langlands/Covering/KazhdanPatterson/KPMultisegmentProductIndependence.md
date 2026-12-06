# Independence of the ordered segment products from the enumeration

This module specializes the comparison of `KPMultisegmentEnumerationIndependence` to the
representations `Z(Δ)` and `L(Δ)` of the family of covers of
`KPMultisegmentHilbertFamily`, and so gives the independence assertion of Kaplan, Lapid
and Zou, *Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field*, Representation Theory 27
(2023), 1041–1087, Theorem 7.5, under hypotheses listed below. The declarations are in
the namespace `Langlands.KazhdanPatterson`.

## Generic statements

For an arbitrary family of cocycles `K s` twisted by `determinantTwist H c`:

- `KPCuspidalSegment.IsSocleRepresentation.of_support_eq`: if `Δ` and `Γ` are cuspidal
  segments with the same support and `X` is a representation `Z(Δ)`, then every `Y`
  heterogeneously equal to `X` is a representation `Z(Γ)`. Proof: the segments have the
  same rank (`KPSegment.rank_eq_of_support_subset`) and the same length (the support has
  `length` elements, `KPCuspidalSegment.support_ncard`), so
  `KPCuspidalSegment.constituents_of_support_eq` transfers the socle condition; the
  private lemma `ndrec_eq_of_heq` identifies the transported representation with `Y`.
- `KPCuspidalSegment.IsHeadRepresentation.of_support_eq`: the same for `L(Δ)`.

## The Hilbert-pairing family

From here on `H` is the Hilbert norm-residue pairing `KTheory.hilbertNormResiduePairing`
of a primitive `n`-th root of unity or its inverse, `K s` is the Steinberg
Kazhdan–Patterson cocycle `steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`, and the covers
are given by `(K s).pointwiseMul (determinantTwist H c)`, as in
`KPMultisegmentHilbertFamily`.

The four properties of `KPMultisegmentEnumerationIndependence` follow from statements of
the Library, which are taken as hypotheses and not proved here:

- `kpProductAssociativityProperty_hilbertFamily`: `KPProductAssociativityStatement`
  gives `KPProductAssociativityProperty` (its third assertion, applied to the family).
- `kpOneBlockProductProperty_hilbertFamily`: `KPOneBlockProductStatement` gives
  `KPOneBlockProductFor`.
- `kpProductCommutationProperty_hilbertFamily`: `KPIrreducibleProductCommutationStatement`
  gives `KPProductCommutationProperty`.
- `hasIrreducibleUnlinkedPairs_socle_hilbertFamily` and
  `hasIrreducibleUnlinkedPairs_head_hilbertFamily`: `KPTwoSegmentProductStatement` (Kaplan,
  Lapid and Zou, Proposition 7.4) gives `HasIrreducibleUnlinkedPairs` for the choices
  `KPCuspidalSegment.IsSocleRepresentation` and `KPCuspidalSegment.IsHeadRepresentation`.
  Proof: after the central characters of the two representations are chosen, the
  irreducibility clause of the statement for the pair `(Δ₁, Δ₂)` is the required
  conclusion up to definitional unfolding, closed with the Library tactic `exact_conv`
  (`Langlands.Tactic.KernelApplication`), which has the kernel check that the hypothesis
  proves the goal.

The two choices are coherent (`KPSegmentRepresentationChoice.IsCoherent`):

- `KPCuspidalSegment.exists_isSocleRepresentation_hilbertFamily` and
  `KPCuspidalSegment.exists_isHeadRepresentation_hilbertFamily`: every cuspidal segment
  has a representation `Z(Δ)` and a representation `L(Δ)`, by
  `KPCuspidalSegment.exists_socle_head_hilbertFamily` with the Library proof
  `kpSegmentSocleHead` of the segment socle and cosocle statement (Kaplan, Lapid and Zou,
  Proposition 7.2).
- `isCoherent_isSocleRepresentation_hilbertFamily` and
  `isCoherent_isHeadRepresentation_hilbertFamily`: the fields are the existence above,
  irreducibility (`KPCuspidalSegment.socle_isIrreducible`,
  `KPCuspidalSegment.head_isIrreducible`), weak equivalence of two choices for the same
  segment (`KPCuspidalSegment.IsSocleRepresentation.weaklyEquivalent` and its head
  version, with `kpHilbertPairing_skew`, `kpHilbertPairing_radical` and
  `kpHilbertFamily_diag`), and the support transfer of the previous section.

## Independence

`KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily` takes the statements
`KPProductAssociativityStatement`, `KPOneBlockProductStatement`,
`KPIrreducibleProductCommutationStatement` and `KPTwoSegmentProductStatement` as
hypotheses, together with

- `hlink`: weakly linked cuspidal segments `a`, `b` satisfy `a.WeaklyPrecedes b` or
  `b.WeaklyPrecedes a`.

This is the proposition `KPWeakLinkOrientation`, written out. The module
`KPMultisegmentEnumerationClause` proves the same comparison without `hlink`, deriving it
with `kpWeakLinkOrientation_of_unique` from `kpHilbertFamily_reducibilityExponentUnique`.

For enumerations `d`, `d'` of degree `r` that are precedence ordered and have the same
segments, and every central character `ω`, any two representations with
`d.IsSocleProduct ω P` and `d'.IsSocleProduct ω P'` are isomorphic, and so are any two with
`d.IsCosocleProduct ω Q` and `d'.IsCosocleProduct ω Q'`. These are the products
`ζ(m)_ω` and `λ(m)_ω` of Theorem 7.5.

Proof. In degree `0` this is the fourth assertion of
`kpMultisegmentClassificationAtRank_zero`. In positive degree, the block comparisons
`kpHilbertFamily_blockComparison` give comparison data with identity cochain, and the
pairing hypotheses are `kpHilbertPairing_skew`, `kpHilbertPairing_radical` and
`kpHilbertFamily_diag`. The products are products for the choices of socle and head
representations (`isSocleProduct_iff_isProductOf`, `isCosocleProduct_iff_isProductOf`),
and `KPMultisegmentOrdering.IsProductOf.nonempty_iso_of_sameSegments`, applied with the
properties and coherence above, compares them.
