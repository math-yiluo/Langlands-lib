# Existence of the ordered segment products for the Hilbert-pairing family

This module works with the family of covers of `KPMultisegmentHilbertFamily`: `H`
is the Hilbert norm-residue pairing or its inverse, `K s` is the Steinberg
Kazhdan–Patterson cocycle `steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`, and
`G s = (K s).pointwiseMul (determinantTwist H c)`. Every statement takes the
hypothesis `hS : KPSegmentSocleHeadStatement`, the Library statement of the
segment socle and cosocle theorem (Kaplan, Lapid and Zou, Proposition 7.2), and
does not prove it. The declarations are in the namespace
`Langlands.KazhdanPatterson`.

## Segment constituents at a common character

`KPSegment.exists_socle_head_hilbertFamily` takes a segment `Δ` (`KPSegment`) whose
base is irreducible and quasicuspidal (`IsKPQuasicuspidal`) and whose exponent is a
reducibility exponent of the base (`IsKPReducibilityExponent`). It gives a central
character `ω` of the cover of `GL_{deg Δ}(F)` and representations `Z`, `L` with
`IsKPSegmentSocle … Δ ω Z` and `IsKPSegmentHead … Δ ω L`.

Proof. Let `m` be the comparison `kpHilbertFamilyBlockMapData` for the segment
shape `Δ.shape`. The ascending and descending members are irreducible
(`KPSegment.member_isIrreducible`). The Library theorem
`exists_compatible_coveredLeviBlockPowerTensor` gives a character `ω` compatible
with the restricted block tensor of the ascending members. By
`KPSegment.compatible_factorsDown_iff` (in `KPMultisegmentCoarseCompatibility`)
it is also compatible with that of the descending members.
`exists_isGenuineMetaplecticTensorProduct` gives metaplectic tensor products `τ` of
the ascending members and `τ'` of the descending members at `ω`. The statement
`hS`, applied to `Δ`, `m`, `ω`, `τ` and `τ'`, gives an irreducible socle `Z` and an
irreducible head `L` of the normalized induction of `τ`. These are the conditions
of `IsKPSegmentSocle` and `IsKPSegmentHead` with the data `m` and `τ`.

`KPCuspidalSegment.exists_socle_head_hilbertFamily` states the same for a
cuspidal segment (`KPCuspidalSegment`), whose base has these properties by
definition.

## The ordered products

`KPMultisegmentOrdering.exists_socleProduct_hilbertFamily` takes `hS`, a positive
degree `r`, an enumeration `d` of degree `r` (`KPMultisegmentOrdering`) and a
central character `ω` with `d.IsCompatible ω`. It gives `P` with
`d.IsSocleProduct ω P`.

Proof. The enumeration is nonempty because the degrees of its segments sum to
`r > 0`. For each segment `d.segments i`, the previous section gives a
representation `Z i` of `Z(Δᵢ)` at some character `ωᵢ`. It is irreducible
(`KPCuspidalSegment.socle_isIrreducible`), and its scalar power values are the
segment scalar products (`KPCuspidalSegment.kpScalarPowerValue_of_socle` with the
comparisons of `kpHilbertFamily_blockComparison`). By
`KPMultisegmentOrdering.coarse_compatible_iff_isCompatible`, the compatibility of
`ω` with `d` is compatibility with the restricted block tensor of the `Z i` on the
segment shape `d.shape`. Then `exists_isGenuineMetaplecticTensorProduct` gives a
metaplectic tensor product `τ` of the `Z i` at `ω`. Its normalized induction
realizes `d.IsSocleProduct ω`.

`KPMultisegmentOrdering.exists_cosocleProduct_hilbertFamily` is the same statement
for the representations `L(Δᵢ)` and `d.IsCosocleProduct ω`, with
`KPCuspidalSegment.head_isIrreducible` and
`KPCuspidalSegment.kpScalarPowerValue_of_head`.
`KPMultisegmentOrdering.exists_products_hilbertFamily` combines the two.

## Source

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a non-archimedean local
field*, Represent. Theory 27 (2023), 1041–1087. Definition 7.1 and Proposition 7.2
(printed p. 1082) define `Z(Δ)_ω` and `L(Δ)_ω` for a compatible `ω` as the socle
and cosocle of `Π(Δ)_ω`. Theorem 7.5 (printed p. 1084) uses
`ζ(m)_ω = (Z(Δ_1) × ⋯ × Z(Δ_k))_ω` and `λ(m)_ω = (L(Δ_1) × ⋯ × L(Δ_k))_ω` for
every compatible `ω`. The paper takes their existence as part of the
construction. This module derives it from the segment theorem, the block
comparisons and the existence of metaplectic tensor products, for every
enumeration of positive degree. The Bernstein–Zelevinsky product is defined in §5.2
(printed p. 1069).
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
