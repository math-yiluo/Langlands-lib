# Enumeration independence of ordered segment products for the Hilbert-pairing family

Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers
of the general linear group over a non-archimedean local field*, Representation Theory 27
(2023), 1041–1087, Theorem 7.5, p. 1084 (PDF p. 44), assert that the products
`ζ(m)_ω = (Z(Δ₁) × ⋯ × Z(Δ_k))_ω` and `λ(m)_ω = (L(Δ₁) × ⋯ × L(Δ_k))_ω` do not depend on
the enumeration of the segments of `m`, among enumerations in which no `Δᵢ` weakly precedes
a later `Δⱼ`. This module states that assertion for the family of covers of
`KPMultisegmentHilbertFamily` with four product statements as its only hypotheses. The
declarations are in the namespace `Langlands.KazhdanPatterson`.

## Setting

`H` is the Hilbert norm-residue pairing `KTheory.hilbertNormResiduePairing` of a primitive
`n`-th root of unity or its inverse. `K s` is the Steinberg Kazhdan–Patterson cocycle
`steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`, and the covers are
`(K s).pointwiseMul (determinantTwist H c)`, as in `KPMultisegmentHilbertFamily` and
`KPMultisegmentProductIndependence`.

## Statement

`KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily_of_statements` takes
the following Library statements as hypotheses:

- `KPProductAssociativityStatement`, associativity of products;
- `KPOneBlockProductStatement`, induction along one block;
- `KPIrreducibleProductCommutationStatement`, commutation of irreducible products;
- `KPTwoSegmentProductStatement`, Proposition 7.4 of Kaplan, Lapid and Zou.

This file does not prove them. Let `d` and `d'` be two orderings
(`KPMultisegmentOrdering`) of rank `r` of the same segments
(`d.multisegment.SameSegments d'.multisegment`), both allowed
(`KPMultisegmentOrdering.IsPrecedenceOrdered`), and let `ω` be a character of the
center of the cover of `GL_r(F)`. Then any two products of the `Z(Δᵢ)` with central
character `ω` along `d` and along `d'` (`KPMultisegmentOrdering.IsSocleProduct`) are
isomorphic. The same holds for the products of the `L(Δᵢ)`
(`KPMultisegmentOrdering.IsCosocleProduct`).

## Proof

The theorem applies `KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily`
(`KPMultisegmentProductIndependence`). Besides the four statements, that theorem asks
that weakly linked segments are in weak precedence order in one of the two directions,
which is the proposition `KPWeakLinkOrientation`. `kpWeakLinkOrientation_of_unique`
(`KPSegmentWeakLinkOrientation`) gives this from uniqueness of the reducibility exponent.
For the Hilbert-pairing family, that uniqueness is
`kpHilbertFamily_reducibilityExponentUnique` (`KPMultisegmentHilbertFamily`).
