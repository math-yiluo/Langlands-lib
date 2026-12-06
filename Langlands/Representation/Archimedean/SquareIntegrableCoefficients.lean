import Langlands.Representation.Archimedean.FormalAdjointCommutant
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Measure

/-! # Square-integrability from a bounded coefficient map -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace InnerProduct Topology

set_option autoImplicit false

namespace Langlands.Archimedean

open FormalAdjointCommutant

variable {G E : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (ρ : G →* (E →L[ℂ] E))
variable (hcont : ∀ x y, Continuous (fun g : G => ⟪x, ρ g y⟫_ℂ))
variable (μ : Measure G)

local notation "coeff" => (fun (x y : E) (g : G) => ⟪x, ρ g y⟫_ℂ)
local notation "L²" => Lp ℂ 2 μ

/-- Vectors whose coefficient map in the second variable has a finite `L²` bound. -/
def boundedCoefficientVectors : Submodule ℂ E where
  carrier := {x | ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ y, eLpNorm (coeff x y) 2 μ ≤ C * ‖y‖ₑ}
  zero_mem' := ⟨0, by simp, fun y => by simp⟩
  add_mem' {x z} := by
    rintro ⟨C, hC, hx⟩ ⟨D, hD, hz⟩
    refine ⟨C + D, ENNReal.add_lt_top.mpr ⟨hC, hD⟩, fun y => ?_⟩
    change eLpNorm (fun g => ⟪x + z, ρ g y⟫_ℂ) 2 μ ≤ (C + D) * ‖y‖ₑ
    simp_rw [inner_add_left]
    rw [add_mul]
    exact (eLpNorm_add_le (f := coeff x y) (g := coeff z y) (by norm_num)).trans
      (add_le_add (hx y) (hz y))
  smul_mem' a x := by
    rintro ⟨C, hC, hx⟩
    refine ⟨‖a‖ₑ * C, ENNReal.mul_lt_top enorm_lt_top hC, fun y => ?_⟩
    have he : coeff (a • x) y = starRingEnd ℂ a • coeff x y := by
      funext g
      simp [inner_smul_left]
    rw [he, eLpNorm_const_smul, RCLike.enorm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx y) zero_le

variable {ρ μ}

include hcont in
private theorem boundedCoefficientVectors_invariant [MeasurableMul₂ G] [μ.IsMulLeftInvariant]
    (hunit : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (g : G) (x : E) (hx : x ∈ boundedCoefficientVectors ρ μ) :
    ρ g x ∈ boundedCoefficientVectors ρ μ := by
  obtain ⟨C, hC, hx⟩ := hx
  refine ⟨C, hC, fun y => ?_⟩
  have he : coeff (ρ g x) y = coeff x y ∘ (g⁻¹ * ·) := by
    funext t
    simp only [Function.comp_apply, map_mul, mul_apply_eq_comp]
    rw [inner_map_right ρ hunit g⁻¹, inv_inv]
  rw [he, eLpNorm_comp_measurePreserving (hcont x y).aestronglyMeasurable
    (measurePreserving_mul_left μ g⁻¹)]
  exact hx y

private def coefficientLinearMap (x : E) (h : ∀ y, MemLp (coeff x y) 2 μ) : E →ₗ[ℂ] L² where
  toFun y := (h y).toLp (coeff x y)
  map_add' y z := by
    change (h (y + z)).toLp _ = (h y).toLp _ + (h z).toLp _
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun g => by simp [inner_add_right])
  map_smul' a y := by
    change (h (a • y)).toLp _ = a • (h y).toLp _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun g => by simp [inner_smul_right])

variable [CompleteSpace E] [MeasurableMul₂ G] [μ.IsMulRightInvariant]

omit [TopologicalSpace G] [BorelSpace G] in
private theorem exists_coefficient_norm_factor
    (hunit : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible ρ) (x : E) (hx : x ∈ boundedCoefficientVectors ρ μ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ y, eLpNorm (coeff x y) 2 μ = ENNReal.ofReal (a * ‖y‖) := by
  obtain ⟨C, hC, hx⟩ := hx
  have hmem (y : E) : MemLp (coeff x y) 2 μ :=
    (hx y).trans_lt (ENNReal.mul_lt_top hC enorm_lt_top)
  let A := (coefficientLinearMap x hmem).mkContinuous C.toReal (fun y => by
    change ‖(hmem y).toLp (coeff x y)‖ ≤ C.toReal * ‖y‖
    rw [Lp.norm_toLp, ← toReal_enorm y, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_lt_top hC enorm_lt_top).ne (hx y))
  have hA (y : E) : ‖A y‖ₑ = eLpNorm (coeff x y) 2 μ := Lp.enorm_toLp (hmem y)
  have htranslate (g : G) (y : E) : A (ρ g y) =
      Lp.compMeasurePreserving (· * g) (measurePreserving_mul_right μ g) (A y) := by
    change (hmem (ρ g y)).toLp _ =
      Lp.compMeasurePreserving (· * g) (measurePreserving_mul_right μ g) ((hmem y).toLp _)
    rw [Lp.toLp_compMeasurePreserving]
    exact MemLp.toLp_congr _ _ (.of_forall fun t => by
      simp [Function.comp_apply, map_mul, mul_apply_eq_comp])
  have hAunit (g : G) (y z : E) : ⟪A (ρ g y), A (ρ g z)⟫_ℂ = ⟪A y, A z⟫_ℂ := by
    rw [htranslate, htranslate]
    let T : L² →ₗᵢ[ℂ] L² := Lp.compMeasurePreservingₗᵢ ℂ (· * g) (measurePreserving_mul_right μ g)
    exact T.inner_map_map _ _
  let B := A† ∘L A
  have hB (g : G) : Commute B (ρ g) := by
    apply ContinuousLinearMap.ext
    intro y
    change B (ρ g y) = ρ g (B y)
    apply ext_inner_right ℂ
    intro z
    have he : ⟪ρ g (B y), z⟫_ℂ = ⟪B y, ρ g⁻¹ z⟫_ℂ := by
      simpa only [inv_inv] using (inner_map_right ρ hunit g⁻¹ (B y) z).symm
    rw [he]
    change ⟪(A†) (A (ρ g y)), z⟫_ℂ = ⟪(A†) (A y), ρ g⁻¹ z⟫_ℂ
    rw [A.adjoint_inner_left, A.adjoint_inner_left, ← hAunit g y (ρ g⁻¹ z)]
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl
  obtain ⟨s, hs⟩ := exists_eq_scalar_of_unitary_commute ρ hunit hirr B hB
  refine ⟨Real.sqrt ‖s‖, Real.sqrt_nonneg _, fun y => ?_⟩
  have hi : ⟪A y, A y⟫_ℂ = ⟪s • y, y⟫_ℂ := by
    rw [← A.adjoint_inner_left y (A y)]
    change ⟪B y, y⟫_ℂ = _
    rw [hs]
    rfl
  have hsq : ‖A y‖ ^ 2 = ‖s‖ * ‖y‖ ^ 2 := by
    simpa only [inner_smul_left, inner_self_eq_norm_sq_to_K, norm_mul, norm_pow,
      RCLike.norm_conj, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] using congrArg norm hi
  have hn : ‖A y‖ = Real.sqrt ‖s‖ * ‖y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (A y)), hsq, Real.sqrt_mul (norm_nonneg s),
      Real.sqrt_sq (norm_nonneg y)]
  rw [← hA y, ← ofReal_norm, hn]

variable [MeasurableInv G] [μ.IsMulLeftInvariant]

omit [CompleteSpace E] [MeasurableMul₂ G] [μ.IsMulRightInvariant] [μ.IsMulLeftInvariant] in
include hcont in
private theorem eLpNorm_coefficient_swap
    (hunit : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (x y : E) :
    eLpNorm (coeff x y) 2 μ = eLpNorm (coeff y x) 2 μ.inv := by
  have hinv : MeasurePreserving (Inv.inv : G → G) μ μ.inv := ⟨measurable_inv, rfl⟩
  rw [← eLpNorm_comp_measurePreserving (hcont y x).aestronglyMeasurable hinv]
  apply eLpNorm_congr_enorm_ae (hcont x y).aestronglyMeasurable
    ((hcont y x).aestronglyMeasurable.comp_measurePreserving hinv)
  refine .of_forall fun g => ?_
  change ‖⟪x, ρ g y⟫_ℂ‖ₑ = ‖⟪y, ρ g⁻¹ x⟫_ℂ‖ₑ
  rw [inner_map_right ρ hunit g, ← inner_conj_symm (ρ g⁻¹ x) y, RCLike.enorm_conj]

include hcont in
/-- A nonzero vector with bounded coefficient maps for the measure and its inverse
implies square-integrability of all coefficients of an irreducible unitary action. -/
theorem memLp_coefficient_of_bounded
    (hunit : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible ρ) {c : E} (hc : c ≠ 0)
    (hcleft : c ∈ boundedCoefficientVectors ρ μ)
    (hcopp : c ∈ boundedCoefficientVectors ρ μ.inv) (x y : E) :
    MemLp (coeff x y) 2 μ := by
  obtain ⟨D, hD, hbound⟩ := hcopp
  let S := boundedCoefficientVectors ρ μ
  have hcS : c ∈ S := hcleft
  have hd : Dense (S : Set E) := dense_of_invariant ρ hirr S
    (boundedCoefficientVectors_invariant hcont hunit) (fun h => hc (by simpa [h] using hcS))
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hd x)
  let M := (D.toReal / ‖c‖) * (‖x‖ + 1) * ‖y‖
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := M))
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun n => coeff (u n) y)
    ?bound (fun n => (hcont (u n) y).aestronglyMeasurable)
    (hcont x y).aestronglyMeasurable ?tendsto
  case bound =>
    have hnorm := (continuous_norm.tendsto x).comp hlim
    filter_upwards [hnorm.eventually (gt_mem_nhds (show ‖x‖ < ‖x‖ + 1 by linarith))] with n hn
    obtain ⟨a, ha, heq⟩ := exists_coefficient_norm_factor hunit hirr (u n) (hu n)
    have hupper' : eLpNorm (coeff (u n) c) 2 μ ≤ D * ‖u n‖ₑ :=
      (eLpNorm_coefficient_swap hcont hunit (u n) c).le.trans (hbound (u n))
    have hmul := ENNReal.toReal_mono (ENNReal.mul_lt_top hD enorm_lt_top).ne hupper'
    rw [heq, ENNReal.toReal_ofReal (mul_nonneg ha (norm_nonneg c)), ENNReal.toReal_mul,
      toReal_enorm] at hmul
    have ha' : a ≤ (D.toReal / ‖c‖) * ‖u n‖ := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ (norm_pos_iff.mpr hc)).mpr hmul
    rw [heq]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right
      (ha'.trans (mul_le_mul_of_nonneg_left hn.le (by positivity))) (norm_nonneg y)
  case tendsto =>
    refine .of_forall fun g => ?_
    have hinner : Continuous (fun w : E => ⟪w, ρ g y⟫_ℂ) := continuous_id.inner continuous_const
    exact (hinner.tendsto x).comp hlim

end Langlands.Archimedean
