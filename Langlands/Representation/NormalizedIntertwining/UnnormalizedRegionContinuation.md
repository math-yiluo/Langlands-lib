# Rational presentations from an arbitrary region of convergence

This module, in the namespace `Langlands.NormalizedIntertwining.Unnormalized`, separates the
construction of rational presentations of the unnormalized block intertwining operators from the
particular region on which the intertwining integrals are shown to converge. The modules
`UnnormalizedRationality`, `UnnormalizedContinuation` and `UnnormalizedPositiveRank` carry out
that construction on the decay region `decayRegion F B σ E` of coefficients with polynomial growth;
their proofs use the region only through three facts, which here become hypotheses on an
arbitrary set `Ω` of unramified characters of the block Levi subgroup `M` of `GL_{m+1}(F)`:

- `Ω` is open (and, for the presentation, contains some `χ_s`);
- full convergence: for every `χ ∈ Ω`, the twist `A ⊗ χ` has full domain
  (`domain … = ⊤`), or equivalently, for admissible `A`, full scalar domain;
- local domination: `CompactIntegralLocallyDominatedOn … A … Ω`.

The proofs are those of the three modules above with the decay region replaced by `Ω`.

## Contents

- `domain_twist_eq_top_of_scalarDomain`: for admissible `A`, full scalar domain of the twist
  gives full domain (the Library's `scalarDomain_eq_domain`, applied to the admissible twist).
- `isRationalOperatorOn_region`: under the three facts, for admissible `A` of finite length, the
  standard compact operators `unnormalizedCompactOperator … A χ` form a rational family on `Ω`
  (`IsRationalOperatorOn`). As in `isRationalOperatorOn_decayRegion`: a uniform polynomial
  numerator (`exists_uniform_standardCompactOperator_numerator`, using the opposite Iwahori
  contraction bases of the source and target radicals), weak continuity from the domination
  (`standardCompactOperator_isWeaklyContinuousOn_of_dominated`), and the Library's criterion
  `transported_isRationalOperatorOn_of_weak_continuity` with local hypersurface divisibility.
- `schemeRegion F B Ω`, the preimage of `Ω` among the characters of the rational points of the
  Levi scheme, with `isOpen_schemeRegion` and `nonempty_schemeRegion`.
- `regionIntertwiner`: the full-source intertwiners `fullSourceIntertwiner` at the characters of
  the scheme region; `regionIntertwiner_rational` transports rationality
  (`isRationalOperatorOn_transport_iff`).
- `regionContinuationData`: the Library's `compactInductionContinuationData` for these
  intertwiners, giving a polynomial numerator and a regular denominator, nonzero on the scheme
  region, which clear the intertwiners there.
- `regionNumeratorCompact`, `regionNumerator`: the numerator at every scheme character, as an
  intertwining map of compact pictures and of the actual inductions
  (`rationalOperatorContinuation_numerator_commutes`); `regionNumerator_compact`,
  `regionNumerator_restriction`, and `regionNumerator_eq_smul` (on the region the numerator is
  the denominator times the intertwiner).
- `schemeParameterMap_mem_schemeRegion`: `χ_s ∈ Ω` puts the scheme character of `s` in the
  scheme region.

## The presentation

```text
theorem exists_presentation_of_region [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (μF : Measure F.Carrier) [μF.IsAddHaarMeasure]
    (hπ : ∀ i, Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (Ω : Set (unramifiedCharacters (leviNorms F B))) (hΩ : IsOpen Ω)
    (hne : ∃ s, parameterMap F B (parameterPoint T s) ∈ Ω)
    (hscalar : ∀ χ ∈ Ω, scalarDomain … ((embeddedInducing T B π 0).twist χ …)
      (inversionMeasure T B μF σ) = ⊤)
    (hdom : CompactIntegralLocallyDominatedOn … (embeddedInducing T B π 0) …
      (inversionMeasure T B μF σ) Ω) :
    ∃ P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
      ∀ s, parameterMap F B (parameterPoint T s) ∈ Ω →
        P.IsRegularAt s ∧ IsIntertwiningIntegral μF σ π s (P.value s)
```

(displayed schematically). The proof is that of `exists_unnormalizedPresentation_positive`: the
Haar measures on the target radical and on its intersection with the source radical compatible
with the inversion measure come from `exists_isCompatible_inversionMeasure`; `A = π_1 ⊗ ⋯ ⊗ π_m`
at `s = 0` is admissible of finite length (`embeddedInducing_zero_isAdmissible`,
`embeddedInducing_zero_hasFiniteLength`); the denominator is pulled back along the block
determinants (`regularPullback`) and is nonzero at the point given by `hne`; the numerator is
the continued numerator read in the fixed compact charts (`exists_sourceChartRetraction`,
`targetChartMap`); and at `s` with `χ_s ∈ Ω` the denominator is nonzero and the value is the
full-source intertwiner, which is the intertwining integral
(`isIntertwiningIntegral_alignSchemeIntertwiner`, `fullSourceIntertwiner_spec`).

## Dependencies

Imports `Langlands.Representation.NormalizedIntertwining.UnnormalizedPositiveRank` and, through
it, the modules `UnnormalizedRationality`, `UnnormalizedContinuation`, `UnnormalizedBridge` and the
Library's continuation and rationality results for compact intertwining operators
(`Langlands.Representation.Plancherel.CompactIntertwiningContinuation`,
`Langlands.Representation.Plancherel.RationalUnramifiedIntertwiningContinuation`,
`Langlands.Representation.Plancherel.CompactIntertwiningWeakRegularity`).
