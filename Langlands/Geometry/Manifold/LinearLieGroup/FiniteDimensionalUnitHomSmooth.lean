import Langlands.Analysis.SmoothNormalizedInverseKernelProof
import Langlands.Analysis.SmoothCompactKernelConvolutionProof
import Langlands.Geometry.Manifold.LinearLieGroup.Units

/-! # Smoothness of continuous homomorphisms into finite-dimensional algebra units -/

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold Topology

namespace Langlands.LinearLieGroup

universe u v w

/-- A continuous homomorphism from a finite-dimensional real Lie group into
the units of a finite-dimensional real Banach algebra is smooth. -/
def FiniteDimensionalUnitHomSmoothStatement : Prop :=
  ∀ (Model : Type u) [NormedAddCommGroup Model] [NormedSpace ℝ Model]
    [FiniteDimensional ℝ Model]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [ChartedSpace Model G] [LieGroup 𝓘(ℝ, Model) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    (A : Type w) [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [CompleteSpace A]
    (haar : Measure G) [haar.IsHaarMeasure] (rho : G →* Aˣ), Continuous rho →
    ContMDiff 𝓘(ℝ, Model) 𝓘(ℝ, A) ∞ rho

set_option maxHeartbeats 1700000 in
theorem finiteDimensionalUnitHomSmooth : FiniteDimensionalUnitHomSmoothStatement.{u, v, w} := by
  intro Model _ _ _ G _ _ _ _ _ _ _ _ _ A _ _ _ _ haar _ rho hRho
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  let r : G → A := fun g => (rho g : A)
  have hr : Continuous r := Units.continuous_val.comp hRho
  have hOne : r 1 = 1 := by simp [r]
  let unitValues : Set A := Set.range (Units.val : Aˣ → A)
  have hOneUnit : (1 : A) ∈ unitValues := ⟨1, rfl⟩
  obtain ⟨ε, hε, hBall⟩ :=
    Metric.mem_nhds_iff.mp (Units.isOpenEmbedding_val.isOpen_range.mem_nhds hOneUnit)
  let U : Set G := {g | ‖r g⁻¹ - 1‖ < ε / 2}
  have hU : U ∈ 𝓝 (1 : G) := by
    apply (isOpen_lt ((hr.comp continuous_inv).sub continuous_const).norm continuous_const).mem_nhds
    show ‖r (1 : G)⁻¹ - 1‖ < ε / 2
    rw [inv_one, hOne, sub_self, norm_zero]
    exact half_pos hε
  obtain ⟨bump, hBumpSmooth, hBumpCompact, hBumpSupport, hNonneg, _, hInt, hMass⟩ :=
    Analysis.smoothNormalizedInverseKernel Model G haar U hU
  let weight (x y : G) := bump (y⁻¹ * x)
  let average (x : G) := ∫ y, weight x y • r y ∂haar
  have hIntegrand (x : G) : Integrable (fun y => weight x y • r y) haar := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hBumpSmooth.continuous.comp (continuous_inv.mul continuous_const)).smul hr
    · exact (hBumpCompact.comp_homeomorph
        ((Homeomorph.inv G).trans (Homeomorph.mulRight x))).smul_right
  let coordinates : A ≃L[ℝ] (Fin (Module.finrank ℝ A) → ℝ) :=
    (Module.finBasis ℝ A).equivFun.toContinuousLinearEquiv
  have hCoordinates : ContMDiff 𝓘(ℝ, Model)
      𝓘(ℝ, Fin (Module.finrank ℝ A) → ℝ) ∞ (coordinates ∘ average) := by
    apply contMDiff_pi_module_iff.mpr
    intro j
    let coordinate : A →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp coordinates.toContinuousLinearMap
    let values : C(G, ℂ) :=
      ⟨fun y => (coordinate (r y) : ℂ), Complex.continuous_ofReal.comp (coordinate.continuous.comp hr)⟩
    have hSmooth := (Analysis.smoothCompactKernelConvolution Model G ℂ haar values
      (fun y => (bump y : ℂ)) (Complex.ofRealCLM.contDiff.contMDiff.comp hBumpSmooth)
      (hBumpCompact.comp_left Complex.ofReal_zero)).2
    have hValue (x : G) :
        (∫ y, (weight x y : ℂ) • values y ∂haar).re = coordinate (average x) := by
      change (∫ y, (weight x y : ℂ) * (coordinate (r y) : ℂ) ∂haar).re = _
      simp_rw [← Complex.ofReal_mul]
      rw [integral_complex_ofReal, Complex.ofReal_re, ← coordinate.integral_comp_comm (hIntegrand x)]
      simp only [map_smul, smul_eq_mul]
    change ContMDiff 𝓘(ℝ, Model) 𝓘(ℝ, ℝ) ∞ (fun x => coordinate (average x))
    rw [← funext hValue]
    exact Complex.reCLM.contDiff.contMDiff.comp hSmooth
  have hAverageSmooth : ContMDiff 𝓘(ℝ, Model) 𝓘(ℝ, A) ∞ average := by
    have h := coordinates.symm.contDiff.contMDiff.comp hCoordinates
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using h
  have hBase : average 1 = ∫ y, bump y⁻¹ • r y ∂haar := by simp only [average, weight, mul_one]
  have hDifference : average 1 - 1 = ∫ y, bump y⁻¹ • (r y - 1) ∂haar := by
    rw [hBase]
    simp_rw [smul_sub]
    rw [integral_sub (by simpa only [weight, mul_one] using hIntegrand 1) (hInt.smul_const 1),
      integral_smul_const, hMass, one_smul]
  have hDistance : ‖average 1 - 1‖ ≤ ε / 2 := by
    rw [hDifference]
    calc
      _ ≤ ∫ y, bump y⁻¹ * (ε / 2) ∂haar :=
        norm_integral_le_of_norm_le (hInt.mul_const _) (Filter.Eventually.of_forall fun y => by
          by_cases hy : bump y⁻¹ = 0
          · simp only [hy, zero_smul, norm_zero, zero_mul, le_refl]
          · have hNear : y⁻¹ ∈ U := hBumpSupport (subset_tsupport _ hy)
            change ‖r y⁻¹⁻¹ - 1‖ < ε / 2 at hNear
            rw [inv_inv] at hNear
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hNonneg _)]
            exact mul_le_mul_of_nonneg_left hNear.le (hNonneg _))
      _ = ε / 2 := by rw [integral_mul_const, hMass, one_mul]
  obtain ⟨unit, hUnit⟩ := hBall (Metric.mem_ball.mpr
    (by rw [dist_eq_norm]; exact hDistance.trans_lt (half_lt_self hε)))
  have hTranslate (x : G) : average x = r x * average 1 := by
    rw [hBase]
    calc
      _ = ∫ y, weight x (x * y) • r (x * y) ∂haar :=
        (integral_mul_left_eq_self (fun y => weight x y • r y) x).symm
      _ = ∫ y, r x * (bump y⁻¹ • r y) ∂haar := by
        apply integral_congr_ae
        filter_upwards with y
        have hArg : (x * y)⁻¹ * x = y⁻¹ := by group
        simp only [weight, hArg, r, map_mul, Units.val_mul, mul_smul_comm]
      _ = _ := (ContinuousLinearMap.mul ℝ A (r x)).integral_comp_comm
        (by simpa only [weight, mul_one] using hIntegrand 1)
  have hRecover : r = fun x => average x * (unit⁻¹ : Aˣ).val := by
    funext x
    rw [hTranslate, ← hUnit, mul_assoc, Units.mul_inv, mul_one]
  change ContMDiff 𝓘(ℝ, Model) 𝓘(ℝ, A) ∞ r
  rw [hRecover]
  exact (((ContinuousLinearMap.mul ℝ A).flip (unit⁻¹ : Aˣ).val).contDiff.contMDiff).comp
    hAverageSmooth

end Langlands.LinearLieGroup
