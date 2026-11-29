import Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitProof
import Langlands.Analysis.CompactSupportSchwartzFamily

/-! # Lapid's Lemma 8 for families depending on a parameter

Lapid 2011, §7, Lemma 8 (`Langlands.GMFamily.orthogonalSetLimit`) bounds
`(2π)^{-dim 𝔞_M^G} ∫ c_M(e^{λ(Y_P)} d_P(λ)) dλ − d_{P₀}(0)` by `C (1 + t)^{-n}` times finitely many
Schwartz seminorms of the `d_P`. In §8, p.328, Lapid applies it to families `d_P(x; λ)` that depend
smoothly on the spectral variable `x` of the wave packets and integrates over `x`. This file
carries out this step.

* `isFamily_mul`: the product of two `(G, M)`-families is a `(G, M)`-family.
* `hasTemperateGrowth_exp_imaginaryEval`, `expMulSchwartz`: `Λ ↦ e^{iΛ(Y)} d(Λ)` is Schwartz.
* `integrable_cM_exp`: for a `(G, M)`-family `d` of Schwartz functions and a positive orthogonal
  set `Y`, the function `x ↦ c_M(e^{λ(Y_P)} d_P)(Λ_x)` is integrable on `𝔞_M^G`
  (Lapid's Corollary 3, `exists_schwartz_cM`, off the walls).
* `tendsto_integral_cM_exp`: if `d_P(x; Λ)` is smooth with compact support in `(x, Λ)` and a
  `(G, M)`-family for every `x`, and `Y_j` are positive orthogonal sets whose distance `t_j` to the
  walls tends to infinity with `‖Y_j‖ ≤ κ (1 + t_j)`, then
  `∫ (2π)^{-dim 𝔞_M^G} ∫ c_M(e^{λ(Y_{j,P})} d_P(x; λ))(Λ_y) dy dx → ∫ d_{P₀}(x; 0) dx`, and the
  outer integrands are integrable. The seminorms of the sections `d_P(x; ·)` are bounded uniformly
  in `x` (`Langlands.Analysis.exists_seminorm_sectionSchwartz_le`), so Lemma 8 gives a bound
  `C'/(1 + t_j)` uniform in `x`; dominated convergence concludes. -/

noncomputable section

open scoped RealInnerProductSpace ContDiff SchwartzMap Topology
open MeasureTheory Filter Complex

namespace Langlands.GMFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- The product of two `(G, M)`-families is a `(G, M)`-family. -/
theorem isFamily_mul {c d : Finset E → StrongDual ℝ a → ℂ} (hc : IsFamily R a c)
    (hd : IsFamily R a d) : IsFamily R a (fun S Λ => c S Λ * d S Λ) :=
  ⟨fun S hS => (hc.1 S hS).mul (hd.1 S hS), fun S hS S' hS' v hv Λ hΛ => by
    simp only [hc.2 S hS S' hS' v hv Λ hΛ, hd.2 S hS S' hS' v hv Λ hΛ]⟩

omit [FiniteDimensional ℝ E] in
/-- `Λ ↦ e^{iΛ(Y)}` has temperate growth. -/
theorem hasTemperateGrowth_exp_imaginaryEval (Y : a) :
    (fun Λ : StrongDual ℝ a => exp (I * (Λ Y : ℂ))).HasTemperateGrowth := by
  have h : (fun Λ : StrongDual ℝ a => exp (I * (Λ Y : ℂ))) =
      (fun s : ℝ => exp (s * I)) ∘ (ContinuousLinearMap.apply ℝ ℝ Y) := by
    funext Λ
    simp [mul_comm]
  have h2 : (fun Λ : StrongDual ℝ a => Λ Y).HasTemperateGrowth := by
    have h3 : (fun Λ : StrongDual ℝ a => Λ Y) =
        ⇑(ContinuousLinearMap.apply ℝ ℝ Y : StrongDual ℝ a →L[ℝ] ℝ) := by
      ext Λ
      simp
    rw [h3]
    exact ContinuousLinearMap.hasTemperateGrowth _
  rw [h]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp h2

/-- The Schwartz function `Λ ↦ e^{iΛ(Y)} d(Λ)`. -/
def expMulSchwartz (Y : a) (d : 𝓢(StrongDual ℝ a, ℂ)) : 𝓢(StrongDual ℝ a, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun Λ : StrongDual ℝ a => exp (I * (Λ Y : ℂ))) d

omit [FiniteDimensional ℝ E] in
@[simp] theorem expMulSchwartz_apply (Y : a) (d : 𝓢(StrongDual ℝ a, ℂ)) (Λ : StrongDual ℝ a) :
    expMulSchwartz Y d Λ = exp (I * (Λ Y : ℂ)) * d Λ := by
  rw [expMulSchwartz, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_exp_imaginaryEval Y),
    smul_eq_mul]

variable [MeasurableSpace E] [BorelSpace E]

/-- **Integrability of `c_M(e^{λ(Y_P)} d_P)` on `𝔞_M^G`.** For a `(G, M)`-family `d` of Schwartz
functions and a positive orthogonal set `Y`, `x ↦ c_M(e^{λ(Y_P)} d_P)(Λ_x)` is integrable: off the
walls it is a Schwartz function (Lapid's Corollary 3, `exists_schwartz_cM`, for the product
family). -/
theorem integrable_cM_exp (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (d : Finset E → 𝓢(StrongDual ℝ a, ℂ)) (hd : IsFamily R a (fun S Λ => d S Λ))
    {Y : Finset E → a} (hY : IsPositiveOrthogonalSet R a Y) :
    Integrable (fun y : relativeSpace R a =>
      cM R a (fun S Λ => exp (I * (Λ (Y S) : ℂ)) * d S Λ) (dualParam R a y)) := by
  obtain ⟨K', C, -, H⟩ := exists_schwartz_cM hR ha 0
  let d' : Finset E → 𝓢(StrongDual ℝ a, ℂ) := fun S => expMulSchwartz (Y S) (d S)
  have hd' : IsFamily R a (fun S Λ => d' S Λ) := by
    have h : IsFamily R a (fun S Λ => exp (I * (Λ (Y S) : ℂ)) * d S Λ) :=
      isFamily_mul (isFamily_exp_of_orthogonal hY) hd
    simpa only [d', expMulSchwartz_apply] using h
  obtain ⟨F, hF, -⟩ := H d' hd'
  let T : 𝓢(StrongDual ℝ a, ℂ) →L[ℂ] 𝓢(relativeSpace R a, ℂ) :=
    SchwartzMap.compCLM ℂ (dualParamCLM R a).hasTemperateGrowth
      ⟨1, 1, fun x => by
        have := norm_le_dualParamCLM x
        simp only [pow_one, one_mul]
        linarith [norm_nonneg (dualParamCLM R a x)]⟩
  refine (T F).integrable.congr ?_
  filter_upwards [ae_offWalls ha] with y hy
  change F (dualParamCLM R a y) = _
  rw [dualParamCLM_apply, hF _ fun S hS => theta_ne_zero_of_offWalls hR ha subset_rfl hS hy]
  simp only [d', expMulSchwartz_apply]

/-- The integrand `(x, y) ↦ c_M(e^{λ(Y_P)} d_P(x; ·))(Λ_y)` is measurable for continuous `d`. -/
theorem measurable_cM_exp_dualParam {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (D : X → Finset E → StrongDual ℝ a → ℂ)
    (hD : ∀ S, Continuous (fun p : X × StrongDual ℝ a => D p.1 S p.2)) (Y : Finset E → a) :
    Measurable (fun p : X × relativeSpace R a =>
      cM R a (fun S Λ => exp (I * (Λ (Y S) : ℂ)) * D p.1 S Λ) (dualParam R a p.2)) := by
  unfold cM
  refine Finset.measurable_sum _ fun S _ => ?_
  have hdp : Continuous (fun p : X × relativeSpace R a => dualParam R a p.2) :=
    (dualParamCLM R a).continuous.comp continuous_snd
  have h1 : Continuous (fun p : X × relativeSpace R a =>
      exp (I * ((dualParam R a p.2) (Y S) : ℂ)) * D p.1 S (dualParam R a p.2)) := by
    refine Continuous.mul ?_ ((hD S).comp (continuous_fst.prodMk hdp))
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        ((ContinuousLinearMap.apply ℝ ℝ (Y S)).continuous.comp hdp)))
  have h2 : Continuous (fun p : X × relativeSpace R a => theta a S (dualParam R a p.2)) :=
    (theta_hasTemperateGrowth S).1.continuous.comp hdp
  exact h1.measurable.mul h2.measurable.inv

/-- **Lemma 8 integrated over a parameter** (Lapid 2011, §8, p.328). Let `d_P(x; Λ)` be smooth
with compact support in `(x, Λ) ∈ X × 𝔞_M^*` and a `(G, M)`-family in `Λ` for every `x`, let
`Y_j` be positive orthogonal sets with `⟪v, Y_{j,P}⟫ ≥ t_j ≥ 0` for the simple roots `v` of every
chamber `P`, `‖Y_{j,P}‖ ≤ κ (1 + t_j)` and `t_j → ∞`, and let `P₀` be a chamber. Then the functions
`G_j(x) = (2π)^{-dim 𝔞_M^G} ∫_{𝔞_M^G} c_M(e^{λ(Y_{j,P})} d_P(x; λ))(Λ_y) dy` are integrable and
`∫ G_j dμ → ∫ d_{P₀}(x; 0) dμ(x)`. -/
theorem tendsto_integral_cM_exp (hR : IsRootSet R) (ha : IsLeviSpace R a) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (D : X → Finset E → StrongDual ℝ a → ℂ)
    (hD : ∀ S, ContDiff ℝ ∞ (fun p : X × StrongDual ℝ a => D p.1 S p.2))
    (hDc : ∀ S, HasCompactSupport (fun p : X × StrongDual ℝ a => D p.1 S p.2))
    (hDf : ∀ x, ∀ S ∈ parabolics R a, ∀ S' ∈ parabolics R a, ∀ v : a,
      IsAdjacentAlong R a S S' v → ∀ Λ : StrongDual ℝ a, Λ v = 0 → D x S Λ = D x S' Λ)
    (Y : ℕ → Finset E → a) (t : ℕ → ℝ) (κ : ℝ) (ht0 : ∀ j, 0 ≤ t j)
    (ht : Tendsto t atTop atTop) (hY : ∀ j, IsPositiveOrthogonalSet R a (Y j))
    (hYt : ∀ j, ∀ S ∈ parabolics R a, ∀ v ∈ simpleRoots a S, t j ≤ ⟪v, Y j S⟫)
    (hYκ : ∀ j, ∀ S ∈ parabolics R a, ‖Y j S‖ ≤ κ * (1 + t j))
    {S₀ : Finset E} (hS₀ : S₀ ∈ parabolics R a) :
    (∀ j, Integrable (fun x => ((((2 * Real.pi) ^ Module.finrank ℝ (relativeSpace R a))⁻¹ : ℝ) : ℂ) *
        (∫ y : relativeSpace R a,
          cM R a (fun S Λ => exp (I * (Λ (Y j S) : ℂ)) * D x S Λ) (dualParam R a y))) μ) ∧
    Tendsto (fun j => ∫ x, ((((2 * Real.pi) ^ Module.finrank ℝ (relativeSpace R a))⁻¹ : ℝ) : ℂ) *
        (∫ y : relativeSpace R a,
          cM R a (fun S Λ => exp (I * (Λ (Y j S) : ℂ)) * D x S Λ) (dualParam R a y)) ∂μ)
      atTop (𝓝 (∫ x, D x S₀ 0 ∂μ)) := by
  classical
  set c : ℂ := ((((2 * Real.pi) ^ Module.finrank ℝ (relativeSpace R a))⁻¹ : ℝ) : ℂ) with hc
  -- the sections as Schwartz functions, and their family property
  let d : X → Finset E → 𝓢(StrongDual ℝ a, ℂ) := fun x S =>
    Langlands.Analysis.sectionSchwartz (hD S) (hDc S) x
  have hd (x : X) (S : Finset E) (Λ : StrongDual ℝ a) : d x S Λ = D x S Λ := rfl
  have hfam (x : X) : IsFamily R a (fun S Λ => d x S Λ) :=
    ⟨fun S _ => Langlands.Analysis.contDiff_section (hD S) x, hDf x⟩
  -- Lemma 8 and the uniform seminorm bounds
  obtain ⟨s, C, hC⟩ := orthogonalSetLimit (E := E) R a hR ha 1 κ
  choose B hB using fun S =>
    Langlands.Analysis.exists_seminorm_sectionSchwartz_le (hD S) (hDc S) s
  set M : ℝ := ∑ S ∈ parabolics R a, max (B S) 0 with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun S _ => le_max_right _ _
  set C' : ℝ := max C 0 with hC'
  set G : ℕ → X → ℂ := fun j x => c * ∫ y : relativeSpace R a,
    cM R a (fun S Λ => exp (I * (Λ (Y j S) : ℂ)) * D x S Λ) (dualParam R a y) with hG
  have hbound (j : ℕ) (x : X) : ‖G j x - D x S₀ 0‖ ≤ C' / (1 + t j) ^ 1 * M := by
    have h := hC (d x) (hfam x) (Y j) (t j) (ht0 j) (hY j) (hYt j) (hYκ j) S₀ hS₀
    have hsum : ∑ S ∈ parabolics R a, (s.sup (schwartzSeminormFamily ℝ (StrongDual ℝ a) ℂ)) (d x S)
        ≤ M := Finset.sum_le_sum fun S _ => (hB S x).trans (le_max_left _ _)
    have hs0 : 0 ≤ ∑ S ∈ parabolics R a,
        (s.sup (schwartzSeminormFamily ℝ (StrongDual ℝ a) ℂ)) (d x S) :=
      Finset.sum_nonneg fun S _ => apply_nonneg _ _
    have hpos : 0 < (1 + t j) ^ 1 := pow_pos (by linarith [ht0 j]) 1
    calc ‖G j x - D x S₀ 0‖
        ≤ C / (1 + t j) ^ 1 * ∑ S ∈ parabolics R a,
          (s.sup (schwartzSeminormFamily ℝ (StrongDual ℝ a) ℂ)) (d x S) := h
      _ ≤ C' / (1 + t j) ^ 1 * ∑ S ∈ parabolics R a,
          (s.sup (schwartzSeminormFamily ℝ (StrongDual ℝ a) ℂ)) (d x S) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) hpos.le) hs0
      _ ≤ C' / (1 + t j) ^ 1 * M :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg (le_max_right _ _) hpos.le)
  -- the support in `x`
  set K : Set X := ⋃ S ∈ parabolics R a,
    Prod.fst '' tsupport (fun p : X × StrongDual ℝ a => D p.1 S p.2) with hKdef
  have hK : IsCompact K :=
    (parabolics R a).isCompact_biUnion fun S _ => (hDc S).image continuous_fst
  have hzero (x : X) (hx : x ∉ K) (S : Finset E) (hS : S ∈ parabolics R a)
      (Λ : StrongDual ℝ a) : D x S Λ = 0 := by
    have hnot : (x, Λ) ∉ tsupport (fun p : X × StrongDual ℝ a => D p.1 S p.2) := by
      intro hmem
      exact hx (Set.mem_biUnion hS ⟨(x, Λ), hmem, rfl⟩)
    exact image_eq_zero_of_notMem_tsupport
      (f := fun p : X × StrongDual ℝ a => D p.1 S p.2) hnot
  have hG0 (j : ℕ) (x : X) (hx : x ∉ K) : G j x = 0 := by
    have hcM : (fun y : relativeSpace R a =>
        cM R a (fun S Λ => exp (I * (Λ (Y j S) : ℂ)) * D x S Λ) (dualParam R a y)) = 0 := by
      funext y
      simp only [cM, Pi.zero_apply]
      exact Finset.sum_eq_zero fun S hS => by rw [hzero x hx S hS, mul_zero, zero_mul]
    simp only [hG, hcM]
    simp
  have hD0 : HasCompactSupport (fun x => D x S₀ 0) :=
    HasCompactSupport.intro hK fun x hx => hzero x hx S₀ hS₀ 0
  obtain ⟨B₀, hB₀⟩ := ((hD S₀).continuous.comp (continuous_id.prodMk continuous_const)
    |>.bounded_above_of_compact_support hD0)
  -- the dominating function
  set bnd : X → ℝ := K.indicator fun _ => B₀ + C' * M with hbnd
  have hbnd_int : Integrable bnd μ :=
    (integrableOn_const hK.measure_lt_top.ne enorm_ne_top).integrable_indicator hK.measurableSet
  have hGb (j : ℕ) (x : X) : ‖G j x‖ ≤ bnd x := by
    by_cases hx : x ∈ K
    · rw [hbnd, Set.indicator_of_mem hx]
      have h1 : C' / (1 + t j) ^ 1 * M ≤ C' * M := by
        have hpos : 1 ≤ (1 + t j) ^ 1 := by rw [pow_one]; linarith [ht0 j]
        have : C' / (1 + t j) ^ 1 ≤ C' := div_le_self (le_max_right _ _) hpos
        exact mul_le_mul_of_nonneg_right this hM0
      calc ‖G j x‖ ≤ ‖G j x - D x S₀ 0‖ + ‖D x S₀ 0‖ := norm_le_norm_sub_add _ _
        _ ≤ C' * M + B₀ := add_le_add ((hbound j x).trans h1) (hB₀ x)
        _ = B₀ + C' * M := add_comm _ _
    · rw [hG0 j x hx, norm_zero, hbnd, Set.indicator_of_notMem hx]
  have hGm (j : ℕ) : AEStronglyMeasurable (G j) μ := by
    have hm := (measurable_cM_exp_dualParam (R := R) D (fun S => (hD S).continuous)
      (Y j)).stronglyMeasurable.integral_prod_right' (ν := volume)
    exact (hm.const_mul c).aestronglyMeasurable
  have hGi (j : ℕ) : Integrable (G j) μ :=
    hbnd_int.mono' (hGm j) (Eventually.of_forall (hGb j))
  refine ⟨hGi, ?_⟩
  refine tendsto_integral_of_dominated_convergence bnd hGm hbnd_int
    (fun j => Eventually.of_forall (hGb j)) (Eventually.of_forall fun x => ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun j => C' / (1 + t j) ^ 1 * M) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => (1 + t j) ^ 1) atTop atTop := by
      simpa only [pow_one] using tendsto_atTop_add_const_left atTop 1 ht
    have h2 := (h1.inv_tendsto_atTop).const_mul C'
    rw [mul_zero] at h2
    have h3 := h2.mul_const M
    rw [zero_mul] at h3
    refine h3.congr fun j => ?_
    simp only [Pi.inv_apply, div_eq_mul_inv]
  exact squeeze_zero (fun j => norm_nonneg _) (fun j => hbound j x) hlim

end Langlands.GMFamily
