import Langlands.Geometry.Manifold.LinearLieGroup.Basic
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Group.Integral

/-! # Invariant differentiation and Haar integration on a linear Lie group -/

open Filter MeasureTheory MeasureTheory.Measure NormedSpace Set
open scoped ContDiff Topology

noncomputable section

namespace Langlands.LinearLieGroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The ambient differential operator extending differentiation along `g exp(tX)`. -/
def leftInvariantDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : A) (F : A → E) (x : A) : E :=
  fderiv ℝ F x (x * X)

theorem contDiff_leftInvariantDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : A) {F : A → E} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (leftInvariantDeriv X F) := by
  exact (hF.fderiv_right (by simp)).clm_apply (by fun_prop)

variable [CompleteSpace A] {G : Subgroup Aˣ} {L : Submodule ℝ A}

namespace IsExpLieAlgebra

variable (h : IsExpLieAlgebra G L)

include h

local notation "val" => (fun g : G => ((g : Aˣ) : A))

/-- The exponential curve realizes the ambient first derivative on the group. -/
theorem hasDerivAt_exp_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : L) (F : A → E) (hF : Differentiable ℝ F) (g : G) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (val (g * h.expG (s • X))))
      (leftInvariantDeriv (X : A) F (val (g * h.expG (t • X)))) t := by
  change HasDerivAt (fun s : ℝ => F (val g * exp (s • (X : A))))
    (fderiv ℝ F (val g * exp (t • (X : A))) ((val g * exp (t • (X : A))) * (X : A))) t
  rw [mul_assoc]
  exact (hF _).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_exp_smul_const (X : A) t).const_mul (val g))

/-- The ambient derivative on the group is supported in the support of the restriction. -/
theorem tsupport_leftInvariantDeriv_subset (X : L) {F : A → ℂ} (hF : Differentiable ℝ F) :
    tsupport (leftInvariantDeriv (X : A) F ∘ val) ⊆ tsupport (F ∘ val) := by
  apply closure_minimal _ isClosed_closure
  intro g hg
  by_contra hn
  have hz : (F ∘ val) =ᶠ[𝓝 g] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
  have hc : Continuous (fun t : ℝ => g * h.expG (t • X)) :=
    continuous_const.mul (h.continuous_expG.comp (continuous_id.smul continuous_const))
  have he : (fun t : ℝ => F (val (g * h.expG (t • X)))) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    have ht : Tendsto (fun t : ℝ => g * h.expG (t • X)) (𝓝 0) (𝓝 g) := by
      simpa using (hc.continuousAt (x := 0)).tendsto
    exact ht.eventually hz
  have hd := h.hasDerivAt_exp_right X F hF g 0
  have hz' := ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq he).unique hd
  exact hg (by simpa [Function.comp_def] using hz'.symm)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
  [IsMulRightInvariant μ]

/-- The integral of an invariant derivative of a compactly supported restriction vanishes. -/
theorem integral_leftInvariantDeriv_eq_zero (X : L) {F : A → ℂ} (hF : ContDiff ℝ ∞ F)
    (hK : HasCompactSupport (F ∘ val)) :
    ∫ g, leftInvariantDeriv (X : A) F (val g) ∂μ = 0 := by
  classical
  let df := leftInvariantDeriv (X : A) F ∘ val
  let K := tsupport (F ∘ val)
  let J := Ioc (-1 : ℝ) 1
  let flow : ℝ → G := fun t => h.expG (t • X)
  let K' : Set G := (fun z : G × ℝ => z.1 * (flow z.2)⁻¹) '' (K ×ˢ Icc (-1 : ℝ) 1)
  have hflow : Continuous flow := h.continuous_expG.comp (continuous_id.smul continuous_const)
  have hK' : IsCompact K' :=
    (hK.prod isCompact_Icc).image (continuous_fst.mul (hflow.comp continuous_snd).inv)
  have hFdiff := hF.differentiable (by simp)
  have hdf : Continuous df := (contDiff_leftInvariantDeriv (X : A) hF).continuous.comp
    (continuous_val_val G)
  have hdfs : tsupport df ⊆ K := h.tsupport_leftInvariantDeriv_subset X hFdiff
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hdf.continuousOn
  let bound := K'.indicator (fun _ : G => max C 0)
  have hb : Integrable bound μ := (integrableOn_const hK'.measure_lt_top.ne).integrable_indicator hK'.measurableSet
  have hJ : J ∈ 𝓝 (0 : ℝ) := mem_of_superset
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (fun _ ht => ⟨ht.1, ht.2.le⟩)
  have hbd (g : G) (t : ℝ) (ht : t ∈ J) : ‖df (g * flow t)‖ ≤ bound g := by
    by_cases hmem : g * flow t ∈ K
    · have hgin : g ∈ K' := ⟨(g * flow t, t), ⟨hmem, ⟨ht.1.le, ht.2⟩⟩, by simp⟩
      exact (hC _ hmem).trans (by simp [bound, hgin])
    · have hz := image_eq_zero_of_notMem_tsupport (fun hm => hmem (hdfs hm))
      simpa [hz, bound] using indicator_nonneg (fun _ _ => le_max_right C 0) (a := g)
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (bound := bound)
    (F := fun t g => F (val (g * flow t))) (F' := fun t g => df (g * flow t)) hJ
    (Eventually.of_forall fun _ =>
      (hF.continuous.comp ((continuous_val_val G).comp (continuous_id.mul continuous_const))).aestronglyMeasurable)
    (by simpa [flow, Function.comp_def] using
      (hF.continuous.comp (continuous_val_val G)).integrable_of_hasCompactSupport hK)
    ((hdf.comp (continuous_id.mul continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall hbd) hb
    (Eventually.of_forall fun g t _ => h.hasDerivAt_exp_right X F hFdiff g t)
  have he (t : ℝ) : (∫ g, F (val (g * flow t)) ∂μ) = ∫ g, F (val g) ∂μ :=
    integral_mul_right_eq_self (fun g => F (val g)) (flow t)
  have hc : HasDerivAt (fun t : ℝ => ∫ g, F (val (g * flow t)) ∂μ) 0 0 :=
    (hasDerivAt_const _ _).congr_of_eventuallyEq (Eventually.of_forall he)
  simpa [flow, df, Function.comp_def] using hD.2.unique hc

/-- Integration by parts for an invariant derivative with respect to a right invariant measure. -/
theorem integral_leftInvariantDeriv_mul (X : L) {F H : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport (F ∘ val)) :
    (∫ g, leftInvariantDeriv (X : A) F (val g) * H (val g) ∂μ) =
      -(∫ g, F (val g) * leftInvariantDeriv (X : A) H (val g) ∂μ) := by
  let df := leftInvariantDeriv (X : A) F ∘ val
  let dh := leftInvariantDeriv (X : A) H ∘ val
  have hdfK : HasCompactSupport df :=
    hK.of_isClosed_subset isClosed_closure
      (h.tsupport_leftInvariantDeriv_subset X (hF.differentiable (by simp)))
  have h₁ : Integrable (fun g => df g * H (val g)) μ :=
    (((contDiff_leftInvariantDeriv (X : A) hF).continuous.comp (continuous_val_val G)).mul
      (hH.continuous.comp (continuous_val_val G))).integrable_of_hasCompactSupport (hdfK.mul_right)
  have h₂ : Integrable (fun g => F (val g) * dh g) μ :=
    ((hF.continuous.comp (continuous_val_val G)).mul
      ((contDiff_leftInvariantDeriv (X : A) hH).continuous.comp (continuous_val_val G))).integrable_of_hasCompactSupport
        (hK.mul_right)
  have hp := h.integral_leftInvariantDeriv_eq_zero μ X (hF.mul hH) (hK.mul_right)
  have hprod (g : G) : leftInvariantDeriv (X : A) (fun a => F a * H a) (val g) =
      df g * H (val g) + F (val g) * dh g := by
    have hF' := (hF.differentiable (by simp) (val g)).hasFDerivAt
    have hH' := (hH.differentiable (by simp) (val g)).hasFDerivAt
    change leftInvariantDeriv (X : A) (F * H) (val g) = _
    rw [leftInvariantDeriv, (hF'.mul hH').fderiv]
    simp [df, dh, leftInvariantDeriv, add_comm, mul_comm]
  simp_rw [hprod] at hp
  rw [integral_add h₁ h₂] at hp
  exact eq_neg_of_add_eq_zero_left hp

end IsExpLieAlgebra
end Langlands.LinearLieGroup
