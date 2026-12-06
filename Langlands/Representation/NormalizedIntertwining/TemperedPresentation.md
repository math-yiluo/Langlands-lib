# Unnormalized presentations regular in the strict tempered range

This module, in the namespace `Langlands.NormalizedIntertwining.TemperedStrict`, proves that for
irreducible admissible tempered blocks and every `s` of the strict chamber (`Re(s_k - s_l) > 0`
on the inversions of `σ`), the unnormalized intertwining operator `M(σ, π, ·)` has a rational
presentation that is regular at `s`, with value at `s` the convergent intertwining integral. The
presentation depends on `s`: it is built from a tempered region chosen for `s`, and it is
regular on that region, which need not contain the whole chamber.

```text
theorem exists_unnormalizedPresentation_tempered [MeasurableSpace F.Carrier]
    [BorelSpace F.Carrier] (μF : Measure F.Carrier) [μF.IsAddHaarMeasure]
    (hπ : ∀ i, Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (s : Fin B.length → ℂ)
    (hs : ∀ kl ∈ permutationInversions B.length σ, 0 < (s kl.1 - s kl.2).re) :
    ∃ P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsUnnormalizedPresentation μF σ π P ∧ P.IsRegularAt s ∧
        IsIntertwiningIntegral μF σ π s (P.value s)
```

Here `B` is a block shape of `N = m + 1`, `F` a `p`-adic field with the structure of its canonical
topological data, and `μF` any additive Haar measure.

## Convergence and domination on the tempered regions

Fix `0 < t ≤ 1/2` and a slack `c > 1`, and let `A = π_1 ⊗ ⋯ ⊗ π_m`
(`embeddedInducing T B π 0`).

- `scalarDomain_twist_eq_top_tempered`: for `χ ∈ temperedRegion F t B σ c`, the twist `A ⊗ χ`
  has full scalar domain for the inversion measure. This is the Library's
  `scalarDomain_twist_eq_top_of_quotientDecay` with the coefficient majorant
  `ξ = leviMajorant F (ord_uniformizerUnit F) t B`, which bounds all coefficients of `A`
  (`exists_coefficient_le_leviMajorant`, by temperedness), the representatives `decayRep F B σ`
  of the quotient, the integrable majorant `temperedMajorant F t B σ c χ`
  (`integrable_temperedMajorant`) and the local decay `isLocallyUniformQuotientDecayOn_tempered`.
- `compactIntegralLocallyDominatedOn_tempered`: the compact-picture integrands are locally
  dominated on `temperedRegion F t B σ c`. For `χ₀` in the region, the decay estimate holds with the
  fixed majorant of `χ₀` on a neighbourhood `N₀` of `χ₀`, hence on its interior;
  `compactIntegralLocallyDominatedOn_of_quotientDecay` applied with the region `interior N₀`
  gives a dominating function near `χ₀`, which is then read on the subtype of the tempered region.

## Proof of the main theorem

Fix `s` in the strict chamber. By `exists_mem_temperedRegion` there is `0 < t ≤ 1/2`, depending
on `s`, with `χ_s ∈ Ω := temperedRegion F t B σ (q^t)`, and `q^t > 1` (`one_lt_slackUnit`). `Ω` is open
(`isOpen_temperedRegion`). The two results above give full scalar convergence and local
domination on `Ω`, so `exists_presentation_of_region` gives a rational family `P` that is regular
with value the intertwining integral at every `s'` with `χ_{s'} ∈ Ω`, in particular at `s`.
Both `t` and `P` are chosen for the given `s`. For fixed `t`, the region can miss points of the
strict chamber. (It need not: for the identity permutation of the one-block shape of `GL₁` the
inversion conditions are vacuous, and the region contains every parameter for every `t`.) For `GL₂` with two singleton blocks and the transposition, the root value of the
inverted pair is `q^{t - g}`, where `g` is the real part of the gap of the parameter on the
inversion (`rootValue_temperedBeta`, `temperedUnif_parameter_val`). A parameter with `g = t/2`
lies in the chamber, but its root value `q^{t/2}` exceeds `1`, so it is not in `Ω`. By
`exists_forall_mem_temperedRegion` there is `c` such that `χ_{s'} ∈ Ω` whenever
`Re(s'_k - s'_l) > c` on the inversions of `σ`; this is `IsUnnormalizedPresentation μF σ π P`.

## Relation to the literature

The convergence of the intertwining integral of a representation induced from tempered data on
the open chamber `Re(s_k - s_l) > 0` (for the inversions of `σ`) is Waldspurger, *La formule de
Plancherel pour les groupes `p`-adiques*, Proposition IV.2.1. This module records its consequence
for the rational presentations of `Langlands.Representation.NormalizedIntertwining.Basic`: at
each point of the chamber some presentation is regular, and its value there is the integral.

## Dependencies

Imports `Langlands.Representation.NormalizedIntertwining.UnnormalizedRegionContinuation`
(`exists_presentation_of_region`) and `Langlands.Representation.NormalizedIntertwining.TemperedRegion`
(`exists_mem_temperedRegion`, `exists_forall_mem_temperedRegion`, and through `TemperedDecay` the
decay estimate and the majorants). `scalarDomain_twist_eq_top_of_quotientDecay` and
`compactIntegralLocallyDominatedOn_of_quotientDecay` are in
`Langlands.Representation.Plancherel.CompactIntertwiningQuotientDecay`.
