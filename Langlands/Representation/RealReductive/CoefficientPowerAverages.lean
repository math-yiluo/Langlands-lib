import Langlands.Analysis.HaarDoubleIntegral
import Langlands.Representation.RealReductive.CoefficientLocalAverages
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Local averages of powers of absolute coefficients -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Langlands.Analysis
open scoped ContDiff Manifold Topology Pointwise

universe u v

namespace Langlands.RealReductive

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

/-- The nonnegative integrand for the finite-exponent criterion on the zero group. -/
def coefficientNormPower (R : RealReductiveGroup 𝔸 G) (f : G → ℂ) (p : ℝ)
    (g : R.zeroGroup) : ℝ := ‖f (g : G)‖ ^ p

private theorem exists_coefficient_powerIntegral_bound (hR : R.IsInnerType) (hP : P.IsMinimal)
    {f : G → ℂ} (hf : Continuous f) (hz : IsEnvelopingCenterFiniteFunction R f)
    (hK : IsKBifiniteFunction R f) {p : ℝ} (hp : 1 ≤ p)
    (right : Bool) {C : Set R.zeroGroup} (hC : IsCompact C) (h1 : C ∈ 𝓝 (1 : R.zeroGroup)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : G, ‖f g‖ ^ p ≤
      B * ∫ x in C, ‖f (localTranslatePoint right g (x : G))‖ ^ p ∂μ := by
  let : T2Space G := R.t2Space
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  obtain ⟨B, hB, h⟩ := exists_coefficient_localIntegral_bound μ hR hP hz hK right hC h1
  have hc := (μ.measure_pos_of_mem_nhds h1).ne'
  have hd : 0 < μ.real C := ENNReal.toReal_pos hc hC.measure_lt_top.ne
  refine ⟨(B * μ.real C) ^ p * (μ.real C)⁻¹, by positivity, fun g => ?_⟩
  let F (x : R.zeroGroup) := ‖f (localTranslatePoint right g (x : G))‖
  have hF : Continuous F := by
    unfold F
    exact (hf.comp (by cases right <;> simp [localTranslatePoint] <;> fun_prop)).norm
  have hpos : 0 ≤ ∫ x in C, F x ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hpow := Real.continuous_rpow_const hp0
  have hj := (convexOn_rpow hp).map_set_average_le (f := F) hpow.continuousOn isClosed_Ici
    hc hC.measure_lt_top.ne (ae_of_all _ fun _ => norm_nonneg _)
    (hF.continuousOn.integrableOn_compact hC) ((hpow.comp hF).continuousOn.integrableOn_compact hC)
  simp only [setAverage_eq, smul_eq_mul] at hj
  calc
    ‖f g‖ ^ p ≤ (B * ∫ x in C, F x ∂μ) ^ p := Real.rpow_le_rpow (norm_nonneg _) (h g) hp0
    _ = (B * μ.real C) ^ p * ((μ.real C)⁻¹ * ∫ x in C, F x ∂μ) ^ p := by
      rw [← Real.mul_rpow (mul_nonneg hB hd.le) (mul_nonneg (inv_nonneg.mpr hd.le) hpos),
        ← mul_assoc, mul_assoc B, mul_inv_cancel₀ hd.ne', mul_one]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hj (by positivity)

/-- The power of a coefficient at a point in the zero group is controlled by its
power integral over two compact neighborhoods, uniformly in the point. -/
theorem exists_coefficient_haarDoubleIntegral_bound (hR : R.IsInnerType) (hP : P.IsMinimal)
    {f : G → ℂ} (hf : Continuous f) (hz : IsEnvelopingCenterFiniteFunction R f)
    (hK : IsKBifiniteFunction R f) {p : ℝ} (hp : 1 ≤ p)
    {C : Set R.zeroGroup} (hC : IsCompact C) (h1 : C ∈ 𝓝 (1 : R.zeroGroup)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : R.zeroGroup, coefficientNormPower R f p g ≤
      B * haarDoubleIntegral μ C (coefficientNormPower R f p) g := by
  let : T2Space G := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let := R.isInvInvariant_zeroGroup_haar hR μ
  obtain ⟨A, hA, ha⟩ := exists_coefficient_powerIntegral_bound μ hR hP hf hz hK hp true
    hC.inv (inv_mem_nhds_one _ h1)
  obtain ⟨B, hB, hb⟩ := exists_coefficient_powerIntegral_bound μ hR hP hf hz hK hp false hC h1
  refine ⟨A * B, mul_nonneg hA hB, fun g => ?_⟩
  let F := coefficientNormPower R f p
  have hF : Continuous F := (Real.continuous_rpow_const (le_trans zero_le_one hp)).comp
    (hf.comp continuous_subtype_val).norm
  have he : (∫ x in C⁻¹, F (g * x) ∂μ) = ∫ u in C, F (g * u⁻¹) ∂μ := by
    rw [← integral_indicator hC.inv.measurableSet, ← integral_indicator hC.measurableSet,
      ← integral_inv_eq_self _ μ]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by by_cases hu : u ∈ C <;> simp [indicator, hu]
  let J (u x : R.zeroGroup) := F (x * g * u⁻¹)
  have hj : Continuous (Function.uncurry J) := hF.comp (by fun_prop)
  have hji := hj.continuousOn.integrableOn_compact (μ := μ.prod μ) (hC.prod hC)
  rw [IntegrableOn, ← Measure.prod_restrict] at hji
  refine (ha (g : G)).trans ?_
  change A * (∫ x in C⁻¹, F (g * x) ∂μ) ≤ A * B * ∫ u in C, ∫ x in C, J u x ∂μ ∂μ
  rw [he, mul_assoc, ← integral_const_mul B]
  refine mul_le_mul_of_nonneg_left (integral_mono
    ((hF.comp (show Continuous (fun u : R.zeroGroup => g * u⁻¹) by fun_prop)).continuousOn.integrableOn_compact hC)
    (hji.integral_prod_left.const_mul B) (fun u => ?_)) hA
  simpa only [localTranslatePoint, Bool.false_eq_true, ite_false, J, F, coefficientNormPower,
    Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using hb ((g : G) * (u : G)⁻¹)

end Langlands.RealReductive
