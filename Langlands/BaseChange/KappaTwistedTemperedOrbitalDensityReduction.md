# The tempered density of `κ`-twisted traces from four statements: proof

The module `Langlands.BaseChange.KappaTwistedTemperedOrbitalDensityReduction` proves

- `kappaTwistedTemperedOrbitalDensity_of_inputs :
  KappaTwistedTemperedOrbitalDensityReductionStatement.{u, v, uW, uV}`,

that is, `KappaTwistedTemperedOrbitalDensityStatement.{u, v, uW}` (Waldspurger 1991,
Lemme III.1, at every regular semisimple element) follows from
`KappaTwistedTemperedTraceVanishingStatement.{u, uW, uV}`,
`KappaTrivialCentralizerRestrictionStatement.{u, v}`,
`KappaRestrictionOrbitalLocalNonvanishingStatement.{u, v}` and
`KappaRestrictionOrbitalDetectionStatement.{u, v, uV}`. The premises are hypotheses of the
theorem; nothing else is assumed.

## Auxiliary results

- `weightedOrbitalIntegral_twistedQuotientConj`: for a topological group `G`, a character
  `ω : G →* Circle`, `x, δ ∈ G` with `ω` trivial on the centralizers of `δ` and of
  `x⁻¹ δ x` (`twistedConj (MonoidHom.id G) x δ`), and a measure `ν` on the quotient by the
  centralizer of `δ`, the weighted orbital integral at `x⁻¹ δ x` for the image of `ν` under
  `twistedQuotientConj` (the map `C_δ g ↦ C_{x⁻¹δx} x⁻¹ g`) equals `ω(x⁻¹)` times the weighted
  orbital integral at `δ` for `ν`. The proof changes variables along the measurable equivalence
  `twistedQuotientConj` (`integral_map_equiv`) and computes the integrand on cosets:
  `ω(x⁻¹ g) f((x⁻¹ g)⁻¹ (x⁻¹ δ x)(x⁻¹ g)) = ω(x⁻¹) · ω(g) f(g⁻¹ δ g)`.
- `kappa_trivial_conj_iff`: `κ ∘ det` is trivial on the centralizer of `x⁻¹ γ x` if and only if
  it is trivial on the centralizer of `γ`. The centralizers correspond under `c ↦ x⁻¹ c x`
  (`conj_mem_twistedCentralizer_iff`), and `κ(det(x⁻¹ c x)) = κ(det c)` because `Circle` is
  commutative.
- `kappaOrbitalIntegral_twistedQuotientConj`: with the same transport of the quotient measure,
  `kappaOrbitalIntegral κ (x⁻¹ γ x) ν' φ = κ(det x⁻¹) · kappaOrbitalIntegral κ γ ν φ`. When
  `κ ∘ det` is trivial on the centralizers, both sides are weighted orbital integrals and the
  first result applies; otherwise both `κ`-orbital integrals are `0` by definition.
- `kappa_pow_finrank_eq_one`: for a finite extension `E/F` of fields and `κ : F^× →* Circle`
  with kernel `LocalClassField.normSubgroup F E`, `κ ^ [E : F] = 1`. For `x ∈ F^×`,
  `x ^ [E : F]` is the norm of the image of `x` in `E^×` (`Algebra.norm_algebraMap`), so it lies
  in the kernel of `κ`.

## The proof of `kappaTwistedTemperedOrbitalDensity_of_inputs`

Introduce the four premises and the data of the conclusion: `F`, `E`, `σ`, `d`, `n` with
`IsCyclicAlgebra σ d` and `0 < n`, the continuous character `κ` with kernel the norm subgroup,
the Haar measure `μ`, the Schwartz–Bruhat function `φ` with vanishing `κ`-twisted traces at the
irreducible admissible tempered representations (spaces in `Type uW`), the regular semisimple
`γ`, and the compatible measures `μγ`, `νγ`. Suppose, for a contradiction, that
`kappaOrbitalIntegral κ γ νγ φ ≠ 0`.

1. Then `κ ∘ det` is trivial on the centralizer of `γ`: otherwise the `κ`-orbital integral is
   `0` by its definition.
2. The first part of `KappaTrivialCentralizerRestrictionStatement` gives `d ∣ n`; write
   `n = m * d` and substitute. The proof then re-installs the topology instances of
   `GL_{md}(F)` (`LocalFieldTopology.generalLinear_*`) and its Borel σ-algebra, which the
   statements introduce inline.
3. `0 < d` because `d = finrank F E` (`Module.finrank_pos`), and `0 < m` from `0 < m * d`.
   `κ ^ d = 1` by `kappa_pow_finrank_eq_one`. `KappaTwistedTemperedTraceVanishingStatement`,
   applied with `n = m * d` and this `d`, turns the hypothesis on tempered representations into
   the vanishing of `twistedDistribution μ π hπ A φ` for every irreducible admissible `π` on a
   space in `Type uV` and every `A` with `IsKappaIntertwiner κ π A`.
4. With the `F`-basis `b = Module.finBasisOfFinrankEq F E _` of `E` indexed by `Fin d`, the
   second part of `KappaTrivialCentralizerRestrictionStatement` gives `g ∈ GL_{md}(F)` and
   `h₀ ∈ GL_m(E)` with `g⁻¹ γ g = restrictionEmbedding b m h₀`.
5. Transport the measures along conjugation by `g`: `μ₀ = map (twistedCentralizerConj _ g γ) μγ`
   is a Haar measure (`ContinuousMulEquiv.isHaarMeasure_map`) and right invariant (the instance
   `map_twistedCentralizerConj_isMulRightInvariant`), and
   `ν₀ = map (twistedQuotientConj _ g γ) νγ` is compatible with `μ` and `μ₀`
   (`isCompatible_twistedQuotientConj`). By `kappaOrbitalIntegral_twistedQuotientConj` the
   `κ`-orbital integral at `g⁻¹ γ g` for `ν₀` is `κ(det g⁻¹)` times the one at `γ`, hence
   nonzero; and `g⁻¹ γ g` is regular semisimple (`isRegularSemisimple_conj_iff`).
6. The step `key` takes a point `δ` with such measures, nonzero `κ`-orbital integral, regular
   semisimple, and `δ = restrictionEmbedding b m h₀`, and substitutes `δ`.
   `KappaRestrictionOrbitalLocalNonvanishingStatement` then gives an open `U ∋ h₀` in
   `GL_m(E)` on which every `restrictionEmbedding b m h` is regular semisimple with nonzero
   `κ`-orbital integrals for all compatible measures. `KappaRestrictionOrbitalDetectionStatement`,
   applied to `U` (nonempty since `h₀ ∈ U`) with the vanishing of step 3, says exactly that this
   cannot happen. This contradiction proves the theorem.

## Sources

The argument is the reduction recorded in the Markdown of
`Langlands.BaseChange.KappaTwistedTemperedOrbitalDensityReductionStatement`: Waldspurger,
*Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme fondamental*,
Canad. J. Math. 43 (1991), Lemme III.1 and its proof, printed pp. 858–859, by the adaptation of
Deligne–Kazhdan–Vignéras (1984), A.2, with the conjugation of the regular elements into
`GL_m(E)` from Henniart–Herb (1995), end of 3.9.
