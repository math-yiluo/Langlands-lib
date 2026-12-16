import Langlands.MathlibBase

open MeasureTheory Topology

namespace Langlands.NormalizedIntertwining.Archimedean

/-- A Lipschitz estimate for integrals against a fixed integrable weight: the map
`φ ↦ ∫ H(y) φ(Ψ y) dρ` on `C(K, ℂ)` with the sup norm is continuous. -/
theorem continuous_integral_mul_comp
    {K Y : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace Y]
    {ρ : Measure Y} {H : Y → ℂ} (hH : Integrable H ρ) {Ψ : Y → K}
    [MeasurableSpace K] [OpensMeasurableSpace K] (hΨ : AEMeasurable Ψ ρ) :
    Continuous fun φ : C(K, ℂ) => ∫ y, H y * φ (Ψ y) ∂ρ := by
  have hint : ∀ φ : C(K, ℂ), Integrable (fun y => H y * φ (Ψ y)) ρ := fun φ =>
    hH.mul_bdd (φ.continuous.measurable.comp_aemeasurable hΨ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => φ.norm_coe_le_norm (Ψ y))
  refine (LipschitzWith.of_dist_le_mul (K := (⟨∫ y, ‖H y‖ ∂ρ, integral_nonneg fun _ => norm_nonneg _⟩ : NNReal))
    fun φ ψ => ?_).continuous
  rw [dist_eq_norm, ← integral_sub (hint φ) (hint ψ)]
  change _ ≤ (∫ y, ‖H y‖ ∂ρ) * dist φ ψ
  rw [dist_eq_norm, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hH.norm.mul_const _) (Filter.Eventually.of_forall fun y => ?_)
  rw [← mul_sub, norm_mul]
  gcongr
  exact (φ - ψ).norm_coe_le_norm (Ψ y)

/-- A complex measure `H ρ` on a Polish space `Y`, with `H` nonvanishing almost everywhere, is
detected by the continuous functions on a compact metrizable space `K` along a continuous
injection `Ψ : Y → K`: if `∫ H(y) φ(Ψ y) dρ = 0` for every `φ` in a star subalgebra of
`C(K, ℂ)` whose closure is everything, then `ρ = 0`. -/
theorem measure_eq_zero_of_integral_mul_comp_eq_zero
    {K Y : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace.PseudoMetrizableSpace K]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ρ : Measure Y} {H : Y → ℂ} (hH : Integrable H ρ) (hH0 : ∀ᵐ y ∂ρ, H y ≠ 0)
    {Ψ : Y → K} (hΨ : Continuous Ψ) (hΨinj : Function.Injective Ψ)
    (𝒜 : StarSubalgebra ℂ C(K, ℂ)) (h𝒜 : 𝒜.topologicalClosure = ⊤)
    (h : ∀ φ ∈ 𝒜, ∫ y, H y * φ (Ψ y) ∂ρ = 0) : ρ = 0 := by
  borelize K
  -- Every continuous function annihilates `H ρ` along `Ψ`.
  have hall : ∀ φ : C(K, ℂ), ∫ y, H y * φ (Ψ y) ∂ρ = 0 := by
    intro φ
    have hclosed : IsClosed {φ : C(K, ℂ) | ∫ y, H y * φ (Ψ y) ∂ρ = 0} :=
      isClosed_eq (continuous_integral_mul_comp hH hΨ.aemeasurable) continuous_const
    have hφ : φ ∈ closure (𝒜 : Set C(K, ℂ)) := by
      rw [← StarSubalgebra.topologicalClosure_coe, h𝒜]
      trivial
    exact closure_minimal (fun ψ hψ => h ψ hψ) hclosed hφ
  -- Replace `H` by a strongly measurable representative.
  set H' := hH.aestronglyMeasurable.mk H with hH'def
  have hH'm : StronglyMeasurable H' := hH.aestronglyMeasurable.stronglyMeasurable_mk
  have hHH' : H =ᵐ[ρ] H' := hH.aestronglyMeasurable.ae_eq_mk
  have hH'int : Integrable H' ρ := hH.congr hHH'
  have hall' : ∀ φ : C(K, ℂ), ∫ y, H' y * φ (Ψ y) ∂ρ = 0 := fun φ => by
    rw [← hall φ]
    exact integral_congr_ae (hHH'.mono fun y hy => by simp [hy])
  have hint : ∀ φ : C(K, ℂ), Integrable (fun y => H' y * φ (Ψ y)) ρ := fun φ =>
    hH'int.mul_bdd (φ.continuous.comp hΨ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => φ.norm_coe_le_norm (Ψ y))
  -- The finite measure `η = Ψ_* (|H| ρ)` on `K`.
  have hH'meas : Measurable H' := hH'm.measurable
  set ν : Measure Y := ρ.withDensity fun y => ‖H' y‖ₑ with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hH'int.2.ne
  have hΨe : MeasurableEmbedding Ψ := hΨ.measurableEmbedding hΨinj
  set η : Measure K := ν.map Ψ with hη
  -- The unimodular function `u = conj H / |H|`, extended measurably to `K`.
  set u : Y → ℂ := fun y => (starRingEnd ℂ) (H' y) / (‖H' y‖ : ℂ) with hu
  have hum : Measurable u := by fun_prop
  have hu_le : ∀ y, ‖u y‖ ≤ 1 := fun y => by
    rcases eq_or_ne (H' y) 0 with h0 | h0
    · simp [hu, h0]
    · simp [hu, h0]
  have hHu : ∀ y, H' y * u y = (‖H' y‖ : ℂ) := fun y => by
    rcases eq_or_ne (H' y) 0 with h0 | h0
    · simp [hu, h0]
    · have : (‖H' y‖ : ℂ) ≠ 0 := by simpa using h0
      rw [hu]
      dsimp only
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
      field_simp
      push_cast
      ring
  obtain ⟨G, hGm, hGu⟩ := hΨe.exists_measurable_extend hum fun _ => ⟨0⟩
  have hGint : Integrable G η := by
    rw [hη, hΨe.integrable_map_iff, hGu]
    exact Integrable.of_bound hum.aestronglyMeasurable 1 (Filter.Eventually.of_forall hu_le)
  -- The total mass `T = ∫ |H| dρ` is at most every positive `ε`.
  set T : ENNReal := ∫⁻ y, ‖H' y‖ₑ ∂ρ with hT
  have hTle : ∀ ε : ENNReal, ε ≠ 0 → T ≤ ε := by
    intro ε hε
    obtain ⟨g, hg, -⟩ := hGint.exists_boundedContinuous_lintegral_sub_le hε
    have hg0 : ∫ y, H' y * g (Ψ y) ∂ρ = 0 := hall' (g : C(K, ℂ))
    have hintg : Integrable (fun y => H' y * g (Ψ y)) ρ := hint (g : C(K, ℂ))
    have key : ∫⁻ k, ‖G k - g k‖ₑ ∂η =
        ∫⁻ y, ‖(‖H' y‖ : ℂ) - H' y * g (Ψ y)‖ₑ ∂ρ := by
      rw [hη, hΨe.lintegral_map, hν,
        lintegral_withDensity_eq_lintegral_mul _ hH'meas.enorm]
      · refine lintegral_congr fun y => ?_
        simp only [Pi.mul_apply]
        rw [show G (Ψ y) = u y from congrFun hGu y, ← enorm_mul, mul_sub, hHu]
      · exact (hGm.comp hΨe.measurable).sub (g.continuous.measurable.comp hΨe.measurable)
          |>.enorm
    have hTeq : T = ‖∫ y, ((‖H' y‖ : ℂ) - H' y * g (Ψ y)) ∂ρ‖ₑ := by
      have hnint : Integrable (fun y => ((‖H' y‖ : ℝ) : ℂ)) ρ := hH'int.norm.ofReal
      rw [integral_sub hnint hintg, hg0, sub_zero, integral_complex_ofReal,
        ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
        ofReal_integral_norm_eq_lintegral_enorm hH'int]
    rw [hTeq]
    exact (enorm_integral_le_lintegral_enorm _).trans (key ▸ hg)
  have hT0 : T = 0 := by
    by_contra hT0
    have hTtop : T ≠ ⊤ := hH'int.2.ne
    exact (ENNReal.half_lt_self hT0 hTtop).not_ge (hTle _ (ENNReal.half_pos hT0).ne')
  -- Hence `H' = 0` almost everywhere, while `H' ≠ 0` almost everywhere.
  have hzero : ∀ᵐ y ∂ρ, H' y = 0 := by
    have := (lintegral_eq_zero_iff' hH'meas.enorm.aemeasurable).1 hT0
    exact this.mono fun y hy => by simpa using hy
  have hfalse : ∀ᵐ y ∂ρ, False := by
    filter_upwards [hzero, hH0, hHH'] with y h1 h2 h3
    exact h2 (h3.trans h1)
  exact ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hfalse)

/-- For a continuous injection `Ψ` from a Polish space into the compact metrizable space `K`,
let `H` be integrable and nonzero almost everywhere for `ρ`. If the real continuous coordinates
`c i` separate points of `K` and `∫ H(y) P(c(Ψ y)) dρ = 0` for every complex polynomial `P`, then
`ρ = 0` by Stone–Weierstrass. -/
theorem measure_eq_zero_of_integral_mul_polynomial_eq_zero
    {ι K Y : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace.PseudoMetrizableSpace K]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ρ : Measure Y} {H : Y → ℂ} (hH : Integrable H ρ) (hH0 : ∀ᵐ y ∂ρ, H y ≠ 0)
    {Ψ : Y → K} (hΨ : Continuous Ψ) (hΨinj : Function.Injective Ψ)
    (c : ι → C(K, ℝ)) (hc : ∀ k k', (∀ i, c i k = c i k') → k = k')
    (h : ∀ P : MvPolynomial ι ℂ,
      ∫ y, H y * MvPolynomial.eval (fun i => (c i (Ψ y) : ℂ)) P ∂ρ = 0) : ρ = 0 := by
  let cC : ι → C(K, ℂ) := fun i => ⟨fun k => (c i k : ℂ), Complex.continuous_ofReal.comp (c i).2⟩
  let 𝒜 : StarSubalgebra ℂ C(K, ℂ) := StarAlgebra.adjoin ℂ (Set.range cC)
  have hstar : star (Set.range cC) = Set.range cC := by
    ext f
    rw [Set.mem_star]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [← star_star f, ← hi]
      ext k
      simp [cC]
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      ext k
      simp [cC]
  have hpoly : ∀ φ ∈ 𝒜, ∃ P : MvPolynomial ι ℂ, ∀ k, φ k = MvPolynomial.eval (fun i => cC i k) P := by
    intro φ hφ
    have hφ' : φ ∈ (𝒜.toSubalgebra) := hφ
    rw [StarAlgebra.adjoin_toSubalgebra, hstar, Set.union_self,
      Algebra.adjoin_range_eq_range_aeval] at hφ'
    obtain ⟨P, rfl⟩ := hφ'
    refine ⟨P, fun k => ?_⟩
    clear hφ
    change (MvPolynomial.aeval cC P) k = _
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  have hsep : 𝒜.topologicalClosure = ⊤ := by
    apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    intro k k' hkk'
    obtain ⟨i, hi⟩ : ∃ i, c i k ≠ c i k' := by
      by_contra! hall
      exact hkk' (hc k k' hall)
    refine ⟨cC i, ⟨cC i, StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩, rfl⟩, ?_⟩
    simpa [cC] using hi
  refine measure_eq_zero_of_integral_mul_comp_eq_zero hH hH0 hΨ hΨinj 𝒜 hsep fun φ hφ => ?_
  obtain ⟨P, hP⟩ := hpoly φ hφ
  simp_rw [hP]
  exact h P

end Langlands.NormalizedIntertwining.Archimedean
