# Assembling the continuation of the Kazhdan–Patterson Eisenstein series

Module `Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationAssembly`, namespace
`Langlands.KazhdanPatterson`.

The module defines the continued Eisenstein series and intertwining operators obtained by gluing
given continuations with the convergent series on the chamber, and proves one theorem,
`kpEisensteinContinuationProperties_of_smoothSections`. The theorem derives
`KPEisensteinContinuationProperties` (module `KPEisensteinContinuationStatement`; the first part
of Theorem II.1.3 of Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§II.1, pp. 108–111) for one cover from four analytic assertions about that cover. The assertions
have the form of parts (1), (3), (4) and (5) of Theorem 2.3 of Bernstein and Lapid (*On the
meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024), p. 191), stated
for all sections `𝓕₀(ω)`. The module does not prove these assertions; it is the step from them to
the conclusion of Kazhdan and Patterson.

## Setting

The variables of the section `General` of `KPEisensteinSeries.lean`: cocycle data `D` for the tame
level with a coefficient group `A` killed by `n`, the integer `c`, the topologies of the local
covers with `hOpen` and `hπ`, `hA`, and the rational lift `σ` with `hσ`. Further, a character
`ε : A →* ℂˣ` and a measure `μ` on `𝔸_K` with the Borel σ-algebra. The theorem assumes `A` finite
and `μ` a Haar measure of covolume one (`IsCovolumeOneAdeleHaar μ`). The topology on the cover is
`D.adelicTopology`. Below, `ω` ranges over the quasicharacters of `kpPowerCenterPreimage D c` with
`IsKPEisensteinCharacter D c σ ε ω` and real exponent `l` (`IsKPEisensteinExponent D c ω l`);
`𝓕₀(ω)` is `kpEisensteinSections D c σ hOpen hπ hA hσ ω`; for a permutation `w`, `ω₁` is a
character with `IsConjugateCharacter (σ (permGL K w)) ω ω₁`, and `wν` is
`kpWeylParameter w ν = (ν (w⁻¹ i))ᵢ`. Meromorphy is `IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)` of
`Langlands.Analysis.Meromorphic.AnalyticSystems`, with an open dense domain of holomorphy. The
predicates `IsKPEisensteinContinuation` (agreement with the Eisenstein series of the flat family
through `f` for `Re ν` sufficiently regular) and `IsKPIntertwiningContinuation` (for `Re ν`
sufficiently regular, the intertwining integral of the flat family through `f` is the height
character of `wν` times the continuation) are those of `KPCoverEisensteinInstance.lean`.

## Definitions

- `kpEisensteinRealExponent D c ω : Fin r → ℝ`: the real exponent `l` of `ω`
  (`IsKPEisensteinExponent D c ω l`) if there is one, and `0` otherwise (decided classically).
  `kpEisensteinRealExponent_eq` proves that it equals every real exponent of `ω`, by
  `IsKPEisensteinExponent.unique`.
- `kpContinuedEisensteinSeries D c σ EisC ω ν f`, for a family `EisC ω f : ℂʳ → (E → ℂ)` of
  continuations: `kpChamberGlue (kpEisensteinRealExponent D c ω)` of the convergent series
  `ν ↦ kpEisensteinSeries D σ (flatBorelFamily p f ν)` and of `EisC ω f`; that is, the
  Eisenstein series of the flat family through `f` at `ν` for `ν` in the chamber
  `kpEisensteinConvergenceSet` of the real exponent of `ω`, and `EisC ω f ν` elsewhere.
- `kpContinuedIntertwining D c hOpen hπ hA σ hσ μ MC w ω ν f`, for a family `MC w ω f` of
  continuations: in the same way, the normalized intertwining integral
  `kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (flatBorelFamily p f ν) ν` (module
  `KPIntertwiningInducedLaw`) on the chamber and `MC w ω f ν` elsewhere.

These are the families `Eis` and `Mw` of `KPEisensteinContinuationProperties` in the proof below.

## The theorem

`kpEisensteinContinuationProperties_of_smoothSections D c hOpen hπ hA σ hσ ε μ hμ hE hM hFE hCoc :
KPEisensteinContinuationProperties D c hOpen hπ hA σ hσ ε μ`, for `[Finite A]`, under the
following hypotheses, each for every admissible `ω` with exponent `l`:

- `hE` (Bernstein–Lapid (1)): there are continuations `Eis f` of the Eisenstein series for
  `f ∈ 𝓕₀(ω)`, with one domain `U` such that `ν ↦ Eis f ν g` is meromorphic with domain `U` for
  every `f` and every `g`.
- `hM` (Bernstein–Lapid (3)): for every `w` and conjugate `ω₁` there are continuations `Mw f` of
  the intertwining integrals `M(w, ν) f`, `f ∈ 𝓕₀(ω)`, meromorphic with one domain `U`, with
  `Mw f ν ∈ 𝓕₀(ω₁)` for `ν ∈ U`.
- `hFE` (Bernstein–Lapid (4)): for every `w`, conjugate `ω₁` and `f ∈ 𝓕₀(ω)`, and any
  continuations `EP` of the Eisenstein series of `f` (domain `DP`), `M'` of `M(w, ·) f` (domain
  `DM`, values in `𝓕₀(ω₁)`) and `EQ h` of the Eisenstein series of `h ∈ 𝓕₀(ω₁)` (one domain `DQ`):
  `EP ν = EQ (M' ν) (wν)` whenever `ν ∈ DP ∩ DM` and `wν ∈ DQ`.
- `hCoc` (Bernstein–Lapid (5)): for every `w`, `w'`, conjugate `ω₁` and `f ∈ 𝓕₀(ω)`, and any
  continuations `M₁` of `M(w, ·) f` (domain `D₁`, values in `𝓕₀(ω₁)`), `M₂` of `M(w'w, ·) f`
  (domain `D₂`) and `MQ h` of `M(w', ·) h` for `h ∈ 𝓕₀(ω₁)` (one domain `DQ`):
  `M₂ ν = MQ (M₁ ν) (wν)` whenever `ν ∈ D₁ ∩ D₂` and `wν ∈ DQ`.

The functional equation and the cocycle relation are thus asked only at parameters where all the
continuations involved are regular, as in Bernstein–Lapid.

## Proof

Choose the continuations `EisC ω l f`, `MC ω l w ω₁ f` and their domains `UE ω l`, `UM ω l w ω₁`
given by `hE` and `hM`. Write `l(ω) = kpEisensteinRealExponent D c ω`, `F f = flatBorelFamily p f`
for the flat family through `f` (`isFlatBorelFamily_flatBorelFamily`), and
`χ w ω = kpEisensteinWeylCharacter D c σ hσ w ω` for the conjugate character, which satisfies
`IsConjugateCharacter` by `isConjugateCharacter_iff_kpEisensteinWeylCharacter`. The families of
the conclusion are

- `Eis = kpContinuedEisensteinSeries D c σ (fun ω => EisC ω l(ω))`;
- `Mw = kpContinuedIntertwining D c hOpen hπ hA σ hσ μ (fun w ω => MC ω l(ω) w (χ w ω))`;
- `U ω = UE ω l(ω) ∩ ⋂_w UM ω l(ω) w (χ w ω)`, open and dense as a finite intersection of open
  dense sets.

By `isMeromorphicOn_kpChamberGlue_kpEisensteinSeries` and
`isMeromorphicOn_kpChamberGlue_kpNormalizedIntertwining`, the glued families agree with the
chosen continuations on their domains and are meromorphic with domain the union of the chamber and
that domain; `IsMeromorphicOn.restrict_domain` restricts the domain to `U ω`. Then:

- on the chamber, `Eis ω ν f` is the series by `kpChamberGlue_of_mem` (a flat family through `f` is
  `F f` by `IsFlatBorelFamily.eq_flatBorelFamily`), and the intertwining integral is the height
  character times `Mw w ω ν f` by `borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining`;
- for `ν ∈ U ω`, `Mw w ω ν f = MC … f ν ∈ 𝓕₀(χ w ω)` by `hM`;
- for `ν ∈ U ω` with `wν ∈ U (χ w ω)`, rewrite both sides with the chosen continuations (the
  exponent of `χ w ω` is `l ∘ w⁻¹` by `IsKPEisensteinExponent.weyl`, and `χ w ω` is admissible by
  `IsKPEisensteinCharacter.weyl`) and apply `hFE` and `hCoc` to them.

A conjugate character `ω₁` equals `χ w ω`, so the last two items give the sections, the functional
equation and the cocycle relation of `KPEisensteinContinuationProperties`.
