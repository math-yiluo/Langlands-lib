import Langlands.MeasureTheory.Function.LpIsometryFamily
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Strong continuity of pointwise isometry families on \(L^2\) -/

noncomputable section

open Filter MeasureTheory

open scoped Topology

set_option autoImplicit false

namespace Langlands

variable {X Y 𝕜 F : Type*} [MeasurableSpace X] {ν : Measure X} [TopologicalSpace Y]
  [FirstCountableTopology Y]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Almost-everywhere pointwise continuous families of isometries act continuously in
the parameter and the vector in `Lp F 2 ν`. -/
theorem continuous_isometryFamilyLp (M : Y → X → F →L[𝕜] F)
    (hM : ∀ y, AEStronglyMeasurable (M y) ν)
    (hiso : ∀ y, ∀ᵐ x ∂ν, ∀ v, ‖M y x v‖ = ‖v‖)
    (hcont : ∀ᵐ x ∂ν, ∀ v, Continuous (fun y => M y x v)) :
    Continuous (fun p : Y × Lp F 2 ν => isometryFamilyLp (M p.1) (hM p.1) (hiso p.1) p.2) := by
  refine continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun y => (isometryFamilyLp (M y) (hM y) (hiso y)).isometry.lipschitzWith) ?_
  intro φ
  let U (y : Y) := isometryFamilyLp (M y) (hM y) (hiso y) φ
  change Continuous U
  rw [continuous_iff_continuousAt]
  intro y₀
  let ψ (y : Y) (x : X) := M y x (φ x) - M y₀ x (φ x)
  have hψ (y : Y) : AEStronglyMeasurable (ψ y) ν :=
    (aestronglyMeasurable_isometryFamily_apply (hM y) (Lp.aestronglyMeasurable φ)).sub
      (aestronglyMeasurable_isometryFamily_apply (hM y₀) (Lp.aestronglyMeasurable φ))
  have hφ : Integrable (fun x => ‖φ x‖ ^ 2) ν := by
    simpa [Real.rpow_natCast] using
      (Lp.memLp φ).integrable_norm_rpow (by norm_num) (by simp)
  have hInt : Continuous (fun y => ∫ x, ‖ψ y x‖ ^ 2 ∂ν) := by
    refine continuous_of_dominated (bound := fun x => (4 : ℝ) * ‖φ x‖ ^ 2)
      (fun y => (hψ y).norm.pow 2) ?_ (hφ.const_mul 4) ?_
    · intro y
      filter_upwards [hiso y, hiso y₀] with x hy hy₀
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := (norm_sub_le (M y x (φ x)) (M y₀ x (φ x)))
      rw [hy, hy₀, ← two_mul] at h
      calc
        ‖ψ y x‖ ^ 2 ≤ (2 * ‖φ x‖) ^ 2 := by gcongr
        _ = _ := by ring
    · filter_upwards [hcont] with x hx
      exact (((hx (φ x)).sub continuous_const).norm).pow 2
  have hnorm (y : Y) : ‖U y - U y₀‖ = Real.sqrt (∫ x, ‖ψ y x‖ ^ 2 ∂ν) := by
    have he := (Lp.coeFn_sub (U y) (U y₀)).trans
      ((coeFn_isometryFamilyLp (M y) (hM y) (hiso y) φ).sub
        (coeFn_isometryFamilyLp (M y₀) (hM y₀) (hiso y₀) φ))
    rw [Lp.norm_def, eLpNorm_congr_ae he]
    change lpNorm (ψ y) 2 ν = _
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (hψ y)]
    simp [Real.sqrt_eq_rpow]
  have hzero : Real.sqrt (∫ x, ‖ψ y₀ x‖ ^ 2 ∂ν) = 0 := by
    rw [← hnorm y₀, sub_self, norm_zero]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [hnorm]
  have hc : Continuous (fun y => Real.sqrt (∫ x, ‖ψ y x‖ ^ 2 ∂ν)) :=
    Real.continuous_sqrt.comp hInt
  simpa only [hzero] using hc.tendsto y₀

end Langlands
