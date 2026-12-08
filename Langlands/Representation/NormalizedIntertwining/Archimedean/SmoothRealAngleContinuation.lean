import Langlands.Analysis.Meromorphic.SmoothTruncatedMellin
import Langlands.Representation.NormalizedIntertwining.Archimedean.SmoothRealAngleKernel
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Holomorphic numerators for the smooth real rank-one angle integral -/

open Filter MeasureTheory Metric Set intervalIntegral
open scoped Topology Nat

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier

open Langlands.TruncatedMellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private abbrev leftAngle : ℝ := Real.pi / 6

private abbrev rightAngle : ℝ := Real.pi - leftAngle

private theorem leftAngle_pos : 0 < leftAngle := div_pos Real.pi_pos (by norm_num)

private theorem leftAngle_le : leftAngle ≤ rightAngle := by
  dsimp only [leftAngle, rightAngle]
  linarith [Real.pi_pos]

private theorem sin_pos_on_middle {θ : ℝ} (hθ : θ ∈ Icc leftAngle rightAngle) :
    0 < Real.sin θ :=
  Real.sin_pos_of_mem_Ioo
    ⟨leftAngle_pos.trans_le hθ.1, hθ.2.trans_lt (sub_lt_self _ leftAngle_pos)⟩

private theorem continuousOn_weight :
    ContinuousOn (fun p : ℂ × ℝ => (Real.sin p.2 : ℂ) ^ (p.1 - 1))
      (univ ×ˢ Icc leftAngle rightAngle) := by
  refine ContinuousOn.cpow (by fun_prop) (by fun_prop) ?_
  intro p hp
  exact Complex.ofReal_mem_slitPlane.2 (sin_pos_on_middle hp.2)

private theorem continuousOn_middle_slice {Y : Type*} [TopologicalSpace Y] {H : ℂ × ℝ → Y}
    (hH : ContinuousOn H (univ ×ˢ Icc leftAngle rightAngle)) (v : ℂ) :
    ContinuousOn (fun θ : ℝ => H (v, θ)) (Icc leftAngle rightAngle) := by
  have hm : MapsTo (fun θ : ℝ => (v, θ)) (Icc leftAngle rightAngle)
      ((univ : Set ℂ) ×ˢ Icc leftAngle rightAngle) := fun θ hθ => mem_prod.mpr ⟨mem_univ v, hθ⟩
  exact hH.comp' (Continuous.prodMk_right v).continuousOn hm

/-- The middle interval is bounded away from the zeroes of the sine, so its contribution is entire. -/
theorem differentiable_middleIntegral (F : ℝ → E) (hF : Continuous F) :
    Differentiable ℂ (middleIntegral F) := by
  intro u
  let g (p : ℂ × ℝ) : E :=
    ((Real.sin p.2 : ℂ) ^ (p.1 - 1) * Complex.log (Real.sin p.2 : ℂ)) • F p.2
  have hlog : ContinuousOn (fun p : ℂ × ℝ => Complex.log (Real.sin p.2 : ℂ))
      (univ ×ˢ Icc leftAngle rightAngle) := by
    refine ((Complex.continuous_ofReal.comp Real.continuous_sin).comp
      continuous_snd).continuousOn.clog ?_
    intro p hp
    exact Complex.ofReal_mem_slitPlane.2 (sin_pos_on_middle hp.2)
  have hg : ContinuousOn g (univ ×ˢ Icc leftAngle rightAngle) :=
    (continuousOn_weight.mul hlog).smul (hF.comp continuous_snd).continuousOn
  have hw (v : ℂ) : ContinuousOn (angleIntegrand F v) (Icc leftAngle rightAngle) :=
    (continuousOn_middle_slice continuousOn_weight v).smul hF.continuousOn
  have hcompact := (isCompact_closedBall u 1).prod (isCompact_Icc (a := leftAngle) (b := rightAngle))
  obtain ⟨C, hC⟩ := hcompact.bddAbove_image
    (hg.mono (prod_mono (subset_univ _) Subset.rfl)).norm
  have he := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := leftAngle) (b := rightAngle))
  have hwint (v : ℂ) : IntegrableOn (angleIntegrand F v) (Ioc leftAngle rightAngle) :=
    ((hw v).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hgint : IntegrableOn (fun θ => g (u, θ)) (Ioc leftAngle rightAngle) :=
    ((continuousOn_middle_slice hg u).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hbound : ∀ᵐ θ ∂volume.restrict (Ioc leftAngle rightAngle),
      ∀ v ∈ ball u 1, ‖g (v, θ)‖ ≤ C :=
    he.mono fun θ hθ v hv =>
      hC (mem_image_of_mem _ (mem_prod.mpr ⟨ball_subset_closedBall hv, Ioc_subset_Icc_self hθ⟩ :
        (v, θ) ∈ closedBall u 1 ×ˢ Icc leftAngle rightAngle))
  have hderiv : ∀ᵐ θ ∂volume.restrict (Ioc leftAngle rightAngle),
      ∀ v ∈ ball u 1, HasDerivAt (fun z => angleIntegrand F z θ) (g (v, θ)) v := by
    filter_upwards [he] with θ hθ v _
    have hz : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (sin_pos_on_middle (Ioc_subset_Icc_self hθ)).ne'
    simpa only [angleIntegrand, g, id_eq, smul_eq_mul, mul_one] using
      (((hasDerivAt_id v).sub_const 1).const_cpow (Or.inl hz)).smul_const (F θ)
  change DifferentiableAt ℂ (fun v => ∫ θ in leftAngle..rightAngle, angleIntegrand F v θ) u
  simp only [integral_of_le leftAngle_le]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc leftAngle rightAngle)) (F := angleIntegrand F) (F' := fun v θ => g (v, θ))
    (bound := fun _ => C) (ball_mem_nhds u zero_lt_one)
    (Eventually.of_forall fun v => (hwint v).aestronglyMeasurable) (hwint u)
    hgint.aestronglyMeasurable hbound (integrable_const C) hderiv).2.differentiableAt

private def endpointNumerator (n : ℕ) (F : ℝ → E) : ℂ → E :=
  numerator (endpointAmplitude F) (taylorCoefficients (n + 1) (endpointAmplitude F))

/-- The numerator on `Re(u) > -(n + 1)` obtained by Taylor subtraction at both endpoints.
For a `C^(n+1)` Banach-valued amplitude and `Re(u) > 0`, it equals the angle
integral multiplied by the factors `u + j` for `0 ≤ j ≤ n`. -/
def angleNumerator (n : ℕ) (F : ℝ → E) (u : ℂ) : E :=
  denominator (n + 1) u • middleIntegral F u + (1 / 2 : ℂ) ^ u •
    (endpointNumerator n F u + endpointNumerator n (fun θ => F (Real.pi - θ)) u)

private theorem differentiable_denominator (n : ℕ) : Differentiable ℂ (denominator n) := by
  unfold denominator
  fun_prop

private theorem differentiable_half_pow : Differentiable ℂ (fun u : ℂ => (1 / 2 : ℂ) ^ u) :=
  fun u => ((hasDerivAt_id u).const_cpow (Or.inl (by norm_num))).differentiableAt

/-- The cleared angle integral is holomorphic on the larger half-plane. -/
theorem differentiableOn_angleNumerator (n : ℕ) {F : ℝ → E} (hF : ContDiff ℝ (n + 1) F) :
    DifferentiableOn ℂ (angleNumerator n F) {u | -((n + 1 : ℕ) : ℝ) < u.re} := by
  have hR : ContDiff ℝ (n + 1) (fun θ => F (Real.pi - θ)) := hF.comp (by fun_prop)
  exact ((differentiable_denominator _).differentiableOn.smul
    (differentiable_middleIntegral F hF.continuous).differentiableOn).add
    (differentiable_half_pow.differentiableOn.smul
      ((differentiableOn_numerator_taylor n (contDiffOn_endpointAmplitude hF)).add
        (differentiableOn_numerator_taylor n (contDiffOn_endpointAmplitude hR))))

/-- On the convergence half-plane the continuation agrees with the cleared integral. -/
theorem angleNumerator_eq_smul_integral [CompleteSpace E] (n : ℕ) {F : ℝ → E}
    (hF : ContDiff ℝ (n + 1) F) {u : ℂ} (hu : 0 < u.re) :
    angleNumerator n F u =
      denominator (n + 1) u • ∫ θ in Ioo 0 Real.pi, angleIntegrand F u θ := by
  have hR : ContDiff ℝ (n + 1) (fun θ => F (Real.pi - θ)) := hF.comp (by fun_prop)
  rw [angleNumerator, endpointNumerator, endpointNumerator,
    numerator_taylor_eq_smul_mellin n (contDiffOn_endpointAmplitude hF) hu,
    numerator_taylor_eq_smul_mellin n (contDiffOn_endpointAmplitude hR) hu,
    angle_integral_eq_mellin F hF.continuous hu, smul_add (denominator _ _), ← smul_add,
    smul_comm ((1 / 2 : ℂ) ^ u) (denominator _ _)]

private theorem norm_middleIntegral_le_on_compact {S : Set ℂ} (hS : IsCompact S) :
    ∃ C ≥ 0, ∀ (F : ℝ → E) (B : ℝ),
      (∀ θ ∈ Icc leftAngle rightAngle, ‖F θ‖ ≤ B) →
      ∀ u ∈ S, ‖middleIntegral F u‖ ≤ C * B := by
  obtain ⟨C, hC⟩ := (hS.prod (isCompact_Icc (a := leftAngle) (b := rightAngle))).bddAbove_image
    (continuousOn_weight.mono (prod_mono (subset_univ _) Subset.rfl)).norm
  refine ⟨max C 0 * |rightAngle - leftAngle|, by positivity, fun F B hB u hu => ?_⟩
  change ‖∫ θ in leftAngle..rightAngle, angleIntegrand F u θ‖ ≤ _
  calc
    _ ≤ (max C 0 * B) * |rightAngle - leftAngle| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      rw [uIoc_of_le leftAngle_le]
      intro θ hθ
      have hθ' := Ioc_subset_Icc_self hθ
      rw [angleIntegrand, norm_smul]
      exact mul_le_mul ((hC (mem_image_of_mem _
        (mem_prod.mpr ⟨hu, hθ'⟩ : (u, θ) ∈ S ×ˢ Icc leftAngle rightAngle))).trans (le_max_left _ _))
        (hB θ hθ') (norm_nonneg _) (le_max_right _ _)
    _ = _ := by ring

/-- On a compact parameter set, a common bound for the middle amplitude and the
endpoint derivatives through order `n+1` bounds the cleared angle integral. -/
theorem norm_angleNumerator_le_on_compact (n : ℕ) {S : Set ℂ} (hS : IsCompact S)
    (hhalf : S ⊆ {u | -((n + 1 : ℕ) : ℝ) < u.re}) :
    ∃ C ≥ 0, ∀ (F : ℝ → E) (B : ℝ), ContDiff ℝ (n + 1) F →
      (∀ θ ∈ Icc (Real.pi / 6) (Real.pi - Real.pi / 6), ‖F θ‖ ≤ B) →
      (∀ j ≤ n + 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin j (endpointAmplitude F) (Icc 0 1) t‖ ≤ B ∧
        ‖iteratedDerivWithin j (endpointAmplitude (fun θ => F (Real.pi - θ))) (Icc 0 1) t‖ ≤ B) →
      ∀ u ∈ S, ‖angleNumerator n F u‖ ≤ C * B := by
  obtain ⟨M, hM₀, hM⟩ := norm_middleIntegral_le_on_compact (E := E) hS
  obtain ⟨N, hN⟩ := norm_numerator_taylor_le_on_compact (E := E) n hS hhalf
  obtain ⟨P, hP⟩ := hS.bddAbove_image (differentiable_denominator (n + 1)).continuous.norm.continuousOn
  obtain ⟨Q, hQ⟩ := hS.bddAbove_image differentiable_half_pow.continuous.norm.continuousOn
  refine ⟨max P 0 * M + max Q 0 * (2 * max N 0), by positivity,
    fun F B hF hB hder u hu => ?_⟩
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB _ (left_mem_Icc.mpr leftAngle_le))
  have hR : ContDiff ℝ (n + 1) (fun θ => F (Real.pi - θ)) := hF.comp (by fun_prop)
  have hNleft : ‖endpointNumerator n F u‖ ≤ max N 0 * B :=
    (hN _ B (contDiffOn_endpointAmplitude hF) (fun j hj t ht => (hder j hj t ht).1) u hu).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hB₀)
  have hNright : ‖endpointNumerator n (fun θ => F (Real.pi - θ)) u‖ ≤ max N 0 * B :=
    (hN _ B (contDiffOn_endpointAmplitude hR) (fun j hj t ht => (hder j hj t ht).2) u hu).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hB₀)
  rw [angleNumerator]
  calc
    _ ≤ ‖denominator (n + 1) u‖ * ‖middleIntegral F u‖ + ‖(1 / 2 : ℂ) ^ u‖ *
        (‖endpointNumerator n F u‖ + ‖endpointNumerator n (fun θ => F (Real.pi - θ)) u‖) := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (norm_add_le (endpointNumerator n F u) (endpointNumerator n (fun θ => F (Real.pi - θ)) u))
        (norm_nonneg ((1 / 2 : ℂ) ^ u)))
    _ ≤ max P 0 * (M * B) + max Q 0 * (max N 0 * B + max N 0 * B) := by
      refine add_le_add ?_ ?_
      · exact mul_le_mul ((hP (mem_image_of_mem _ hu)).trans (le_max_left _ _))
          (hM F B hB u hu) (norm_nonneg _) (le_max_right _ _)
      · exact mul_le_mul ((hQ (mem_image_of_mem _ hu)).trans (le_max_left _ _))
          (add_le_add hNleft hNright) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)
    _ = _ := by ring

end Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
