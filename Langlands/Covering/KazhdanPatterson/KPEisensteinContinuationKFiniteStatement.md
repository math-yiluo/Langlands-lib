# Meromorphic continuation for archimedean compact-finite sections

`Langlands.KazhdanPatterson.KPEisensteinContinuationKFiniteStatement` states a version of the
first part of Kazhdan and Patterson, *Metaplectic forms* (1984), Theorem II.1.3, p. 111.
It uses the section space of §II.1, p. 108, with an additional finiteness condition at infinity.
This module states the result and gives no proof.

## Sections and cover

For general restricted-product cocycle data `D`, `KPEisensteinContinuationKFiniteProperties`
uses the same arguments as `KPEisensteinContinuationProperties`. For each character `ω`, let
`S ω` be the set of members of `kpEisensteinSections D c σ hOpen hπ hA hσ ω` satisfying
`IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f`.
Thus the sections retain their transformation law, continuity, archimedean smoothness and finite
level. In addition, the right translates by the full inverse image of the standard archimedean
compact subgroup must span a finite-dimensional complex vector space. The subgroup is orthogonal
at real places and unitary at complex places, embedded with trivial finite component. The
condition allows the finite-dimensional space to depend on the section.

As in `KPEisensteinContinuationStatement`, the assertion specializes the properties to the
Hilbert-symbol cover `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData` with parameter `c`
and its rational lift `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`. It keeps all the
same number field, root of unity, rank, local Steinberg, splitting and topology hypotheses.
It quantifies over every injective coefficient character `ε` and every additive Haar measure
`μ` giving the adelic quotient by the number field volume one.

## Formulas

The witnesses `Eis`, `Mw` and `U` have the ambient types of the unrestricted statement.
Fix an admissible quasicharacter `ω` of `kpPowerCenterPreimage D c` extending `ε`, a real
exponent `l` of `ω` and `f ∈ S ω`. Write `(wν)ᵢ = ν (w⁻¹ i)`.

1. Whenever the adjacent differences of `l + Re ν` exceed one, every flat family `F` through
   `f` satisfies `Eis ω ν f = kpEisensteinSeries D σ (F ν)`. For every permutation `w`, point
   `g` of the cover and Iwasawa diagonal `t` of its projection, the intertwining integral of
   `F ν` at `g` equals `borelHeightCharacter (wν) t * Mw w ω ν f g`.
2. At every `g` the two scalar functions of `ν` are meromorphic on `ℂʳ` in the sense of
   `IsMeromorphicOn`, with the same open dense domain of holomorphy `U ω` for all such
   sections, points and permutations. The chamber identities hold throughout the chamber,
   including points outside the chosen domain.
3. For `ω₁` conjugate to `ω` by the rational lift of the permutation matrix of `w`, the
   normalized value `Mw w ω ν f` belongs to `S ω₁` for every `ν ∈ U ω`. If also `wν ∈ U ω₁`,
   then `Eis ω ν f = Eis ω₁ (wν) (Mw w ω ν f)` and, for every `w'`,
   `Mw (w' * w) ω ν f = Mw w' ω₁ (wν) (Mw w ω ν f)`.

The extra output condition in part 3 makes both compositions meaningful on the restricted
spaces. Its mathematical basis is that right translation by this compact subgroup preserves
the Iwasawa height and commutes with the intertwining integral in the chamber. Linear relations
among the translates then extend by meromorphic uniqueness. The section space does not have
to be preserved by arbitrary archimedean translations for these formulas.
