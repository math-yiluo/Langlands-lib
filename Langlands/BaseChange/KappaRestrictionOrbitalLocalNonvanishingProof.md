# Proof: nonvanishing of `κ`-orbital integrals near a regular element of `GL_m(E)`

The module `Langlands.BaseChange.KappaRestrictionOrbitalLocalNonvanishingProof` proves
`KappaRestrictionOrbitalLocalNonvanishingStatement.{u, v}` (module
`Langlands.BaseChange.KappaRestrictionOrbitalLocalNonvanishingStatement`) as the theorem
`kappaRestrictionOrbitalLocalNonvanishing`. The main step is a statement on `GL_n(F)` for an
arbitrary locally constant character `ω : GL_n(F) →* Circle`. The statement for `GL_m(E)` follows
by taking `n = md` and `ω = κ ∘ det` and pulling back along `restrictionEmbedding b m`.

## Declarations

- `exists_quotient_eq_smul_of_isCompatible`: let `G` be a second countable, locally compact
  Hausdorff topological group with its Borel σ-algebra and `δ ∈ G`. If `ν₁` is compatible with
  the Haar measures `μ`, `μ₁` and `ν₂` with `μ'`, `μ₂` (on `G` and the centralizer of `δ`,
  `μ₁` and `μ₂` right invariant), then `ν₂ = c • ν₁` for some nonzero `c : ℝ≥0`.
- `weightedOrbitalIntegral_ne_zero_of_isCompatible`: under the same hypotheses, for a character
  `ω` trivial on the centralizer of `δ` and any `f : G → ℂ`, the `ω`-weighted orbital integral of
  `f` at `δ` is nonzero for `ν₂` if and only if it is nonzero for `ν₁`.
- `RegularOrbitalChart.weight_trivial_of_mem_parameters`: a character trivial on the fixed
  centralizer `c.centralizer` of an orbital chart `c` is trivial on the centralizer of every
  point whose parameter lies in the chart.
- `exists_isOpen_weightedOrbitalIntegral_ne_zero`: let `F` be a nonarchimedean local field of
  characteristic zero, `ω` a locally constant character of `GL_n(F)`, `φ` a Schwartz–Bruhat
  function and `γ₀` regular semisimple with `ω` trivial on `glCentralizer γ₀`. If the
  `ω`-weighted orbital integral of `φ` at `γ₀` is nonzero for one compatible choice of measures,
  then there is an open `V ∋ γ₀` such that every `γ ∈ V` is regular semisimple, `ω` is trivial on
  `glCentralizer γ`, and the `ω`-weighted orbital integral of `φ` at `γ` is nonzero for every
  compatible choice of measures.
- `isOpen_normSubgroup_of_localField`: for a finite extension `E/F`, the norm subgroup
  `LocalClassField.normSubgroup F E` is open in `F^×`.
- `isLocallyConstant_of_ker_eq_normSubgroup`: a character `κ` of `F^×` with kernel the norm
  subgroup is locally constant.
- `kappaRestrictionOrbitalLocalNonvanishing`: the target statement.

## Proof

**Change of measures.** Haar measures on `G` and on the closed centralizer are unique up to a
positive scalar (`isMulLeftInvariant_eq_smul`, `haarScalarFactor_pos_of_isHaarMeasure`).
Rescaling the ambient measure rescales a compatible quotient measure by the same factor
(`IsCompatible.smul_ambient`), and two quotient measures compatible with the same ambient measure
and proportional centralizer measures are proportional (`IsCompatible.eq_smul_of_subgroup_smul`).
Hence `ν₂ = c • ν₁` with `c ≠ 0`, and the weighted orbital integral for `c • ν₁` is `c` times the
one for `ν₁` (`integral_smul_nnreal_measure`).

**Characters along a chart.** A point `r` of an orbital chart `c` with parameter in the chart is
`x⁻¹ s x` for the chart representative `s`. If `t` centralizes `r`, then `x t x⁻¹` centralizes
`s`, so it lies in `c.centralizer` (`c.stabilizer`), and `ω t = ω (x t x⁻¹) = 1`.

**The main step on `GL_n(F)`.** Let `R` be the regular semisimple locus.

1. `exists_normalizedOrdinaryProfiles` gives normalized centralizer and quotient measures `M` on
   `R`, compatible with `μ`, together with profile data `D` for the coefficient map
   `coefficients : R → F^n` (the coefficients of the characteristic polynomial).
2. `exists_ordinaryRegularOrbitalChart` gives an orbital chart `c` whose open parameter set
   contains the coefficients of `γ₀`. Since `ω` is trivial on `glCentralizer γ₀`, it is trivial
   on `c.centralizer` (`RegularOrbitalChart.weight_trivial_of_chartPoint`), hence on the
   centralizer of every point with parameter in the chart.
3. A compact open neighbourhood `K` of `coefficients γ₀` inside the chart parameters gives the
   clopen set `W = coefficients⁻¹(K)` of `GL_n(F)`. Every element of `W` has the coefficients of
   a chart representative, which is regular semisimple; since regular semisimplicity depends
   only on the coefficients (`isRegularSemisimple_iff_separable_coefficients`), `W ⊆ R`.
4. The cutoff `ψ` of `φ` to `W` (`SchwartzBruhat.extendZero` of
   `SchwartzBruhat.restrictClosed`) is a Schwartz–Bruhat function supported in `R`. Since `W` is
   conjugation invariant (`coefficients_conj`), `ψ` and `φ` agree on the conjugacy class of every
   `r ∈ R` with `coefficients r ∈ K`, so their normalized weighted integrals agree there
   (`normalizedWeightedIntegral_congr_orbit`).
5. On the open subset `Y = {r ∈ R | coefficients r ∈ K}` of `R`, the character `ω` is trivial
   on all centralizers by step 2, and `locallyConstant_normalizedWeightedIntegral_pullback`,
   applied to `ψ` and the inclusion `Y → R`, shows that `r ↦ normalizedWeightedIntegral M ω ψ r`
   is locally constant on `Y`. Take an open `O ⊆ Y` containing `γ₀` on which it is constant.
6. At `γ₀`, the normalized integral of `φ` is the weighted orbital integral for the normalized
   measures (`normalizedWeightedIntegral_of_trivial`), which is nonzero by the change of
   measures. By steps 4 and 5, the normalized integral of `φ` at every `γ ∈ O` equals its value
   at `γ₀`, so it is nonzero, and by the change of measures again the weighted orbital integral
   at `γ` is nonzero for every compatible choice. The set `V` is the image of `O` in `GL_n(F)`,
   open because `Y` is open in `R` and `R` is open in `GL_n(F)` (`D.isOpen`).

**The norm subgroup.** For `d = [E : F] ≠ 0`, the `d`-th powers form a neighbourhood of `1` in
`F^×` (`Global.AdelicFunctoriality.range_pow_mem_nhds_one`, with the normed field structure
`LocalGalois.localNormedField F`), and `u^d = N_{E/F}(u)` for `u ∈ F^×`
(`Algebra.norm_algebraMap`). So the norm subgroup contains a neighbourhood of `1` and is open
(`Subgroup.isOpen_of_mem_nhds`). A character with open kernel is locally constant: it is constant
on each coset `x · ker κ`.

**The target statement.** Put `ω = κ ∘ det`, locally constant because `κ` is and `det` is
continuous. The hypothesis `kappaOrbitalIntegral κ γ₀ ν₀ φ ≠ 0` forces `ω` to be trivial on
`glCentralizer γ₀`, since `kappaOrbitalIntegral` is `0` otherwise, and then the
`κ`-orbital integral is the `ω`-weighted orbital integral. The main step gives the open set `V`,
and `U = (restrictionEmbedding b m)⁻¹(V)` is open in `GL_m(E)` because `restrictionEmbedding b m`
is continuous (`isClosedEmbedding_restrictionEmbedding`). At every `h ∈ U`, the main step gives
that `γ = restrictionEmbedding b m h` is regular semisimple, that `ω` is trivial on
`glCentralizer γ`, and that the weighted orbital integral, which is then
`kappaOrbitalIntegral κ γ νh φ`, is nonzero for every compatible choice of measures.

## Relation to the literature

The statement's Markdown cites the sources: Harish-Chandra's local constancy of orbital
integrals on the regular set (Lemmas 19 and 20 of his 1970 notes), Kottwitz's weighted form
(Theorem 17.11 in the 2005 Clay volume), and its use by Deligne–Kazhdan–Vignéras (A.2.c) and
Waldspurger (Lemme III.1). The proof here follows the same idea, but obtains local constancy from
the Library's orbital charts on the coefficient space rather than from a direct argument on a
Cartan subgroup. It does not use the argument that the centralizer of `restrictionEmbedding b m h`
lies in `GL_m(E)`. The triviality of `κ ∘ det` on the centralizers near `γ₀` comes from its
triviality at `γ₀`, which the nonvanishing hypothesis supplies, transported through the chart.
