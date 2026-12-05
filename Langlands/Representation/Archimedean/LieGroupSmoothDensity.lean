import Langlands.Analysis.SmoothCompactKernelConvolutionProof
import Langlands.Analysis.SmoothNormalizedInverseKernelProof
import Langlands.Representation.Archimedean.SmoothVectors
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Norm density of smooth vectors for a Lie group -/

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

namespace Langlands.Archimedean

/-- In a strongly continuous Banach representation of a finite-dimensional real Lie
group, the smooth vectors are norm dense. -/
def LieGroupSmoothDensityStatement : Prop :=
  ∀ (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [ChartedSpace A G] [LieGroup 𝓘(ℝ, A) ∞ G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (π : G →* (E →L[ℂ] E)),
    (∀ v, Continuous (orbitMap π v)) → Dense (smoothVectors 𝓘(ℝ, A) π : Set E)

theorem lieGroupSmoothDensity : LieGroupSmoothDensityStatement := by
  intro A _ _ _ G _ _ _ _ _ _ _ _ _ μ _ E _ _ _ π hπ v
  rw [Metric.mem_closure_iff]
  intro ε hε
  let U : Set G := {g | ‖π g⁻¹ v - v‖ < ε / 2}
  have hU : U ∈ 𝓝 (1 : G) := by
    have h : Continuous (fun g : G => ‖π g⁻¹ v - v‖) :=
      (((hπ v).comp continuous_inv).sub continuous_const).norm
    exact h.continuousAt (gt_mem_nhds (by simpa using half_pos hε))
  obtain ⟨κ, hκ, hκc, hκU, hκpos, -, hκi, hκnorm⟩ :=
    Analysis.smoothNormalizedInverseKernel A G μ U hU
  let f : G → ℂ := fun g => κ g
  have hf : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, ℂ) ∞ f :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hκ
  have hfc : HasCompactSupport f := hκc.comp_left Complex.ofReal_zero
  let w : C(G, E) := ⟨orbitMap π v, hπ v⟩
  obtain ⟨hint, hs⟩ := Analysis.smoothCompactKernelConvolution A G E μ w f hf hfc
  have hfi : Integrable (fun y : G => f y⁻¹ • π y v) μ := by
    have h : Integrable (fun y : G => f (y⁻¹ * 1) • π y v) μ := hint 1
    simpa only [mul_one] using h
  let z := ∫ y, f y⁻¹ • π y v ∂μ
  have hz : orbitMap π z = fun p : G => ∫ y, f (y⁻¹ * p) • w y ∂μ := by
    funext p
    change π p (∫ y, f y⁻¹ • π y v ∂μ) = ∫ y, f (y⁻¹ * p) • π y v ∂μ
    rw [← (π p).integral_comp_comm hfi,
      ← integral_mul_left_eq_self (fun y : G => f (y⁻¹ * p) • π y v) p]
    apply integral_congr_ae
    filter_upwards with y
    rw [map_smul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, map_mul, mul_apply_eq_comp]
  refine ⟨z, ?_, ?_⟩
  · change ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ (orbitMap π z)
    rw [hz]
    exact hs
  have hsmul (y : G) : f y⁻¹ • π y v = κ y⁻¹ • π y v :=
    algebraMap_smul ℂ (κ y⁻¹) (π y v)
  have hi : Integrable (fun y : G => κ y⁻¹ • π y v) μ := by
    simpa only [hsmul] using hfi
  have hsub : z - v = ∫ y, κ y⁻¹ • (π y v - v) ∂μ := by
    simp only [z, hsmul, smul_sub, integral_sub hi (hκi.smul_const v),
      integral_smul_const, hκnorm, one_smul]
  have hbound : ‖z - v‖ ≤ ε / 2 := by
    rw [hsub]
    calc
      _ ≤ ∫ y, κ y⁻¹ * (ε / 2) ∂μ := by
        apply norm_integral_le_of_norm_le (hκi.mul_const (ε / 2))
        filter_upwards with y
        rw [norm_smul, Real.norm_of_nonneg (hκpos _)]
        by_cases hy : κ y⁻¹ = 0
        · simp [hy]
        · exact mul_le_mul_of_nonneg_left (show ‖π y v - v‖ < ε / 2 by
            simpa [U] using hκU (subset_tsupport κ hy)).le (hκpos _)
      _ = ε / 2 := by rw [integral_mul_const, hκnorm, one_mul]
  rw [dist_comm, dist_eq_norm]
  exact hbound.trans_lt (half_lt_self hε)

end Langlands.Archimedean
