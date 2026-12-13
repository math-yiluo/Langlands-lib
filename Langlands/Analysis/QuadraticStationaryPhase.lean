import Langlands.Analysis.QuadraticStationaryPhaseStatement
import Langlands.Analysis.QuadraticFourierLimit
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Leading quadratic stationary phase for arbitrary additive Haar measure -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis

open MeasureTheory Filter QuadraticPhase
open scoped ENNReal NNReal Topology ContDiff

universe u

namespace QuadraticPhase

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma coordinates (B : LinearMap.BilinForm ℝ E) (hs : B.IsSymm) (hn : B.Nondegenerate) :
    ∃ (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (b : Fin (Module.finrank ℝ E) → ℂ),
      (∀ i, (b i).im ≠ 0) ∧ (∀ i, (b i).re = 0) ∧
      ∀ x, Complex.exp (Complex.I * (B x x : ℂ)) = kernel b (e x) := by
  have h : (QuadraticMap.associated (R := ℝ) B.toQuadraticMap).SeparatingLeft := by
    rw [show QuadraticMap.associated (R := ℝ) B.toQuadraticMap = B from
      QuadraticMap.associated_left_inverse ℝ hs.eq]
    exact hn.1
  obtain ⟨w, hw, ⟨q⟩⟩ :=
    QuadraticForm.equivalent_one_neg_one_weighted_sum_squared B.toQuadraticMap h
  let e := q.toLinearEquiv.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
  refine ⟨e, fun i => -Complex.I * w i, ?_, ?_, ?_⟩
  · intro i
    rcases hw i with hi | hi <;> simp [hi]
  · intro i
    simp
  · intro x
    have hx : B x x = ∑ i, w i * (e x i * e x i) := by
      simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul] using! (q.map_app x).symm
    rw [hx, kernel, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
lemma integral_coordinates {ι : Type} [Fintype ι] (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] EuclideanSpace ℝ ι) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ f : E → ℂ, (∫ x, f x ∂μ) = d * ∫ z, f (e.symm z) := by
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  let c := Measure.addHaarScalarFactor (μ.map e) volume
  have hp : 0 < (c : ℝ) := NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)
  have he : μ.map e = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨(c : ℝ), Complex.ofReal_ne_zero.mpr hp.ne', fun f => ?_⟩
  calc
    _ = ∫ x, f (e.symm (e x)) ∂μ := by simp
    _ = ∫ z, f (e.symm z) ∂μ.map e :=
      (integral_map_equiv e.toHomeomorph.toMeasurableEquiv (fun z => f (e.symm z))).symm
    _ = _ := by
      rw [he]
      change (∫ z, f (e.symm z) ∂(c : ℝ≥0∞) • volume) = _
      rw [integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul]

end QuadraticPhase

/-- The nonzero leading coefficient is the Haar scale times the diagonal Gaussian factor. -/
theorem quadraticStationaryPhase : QuadraticStationaryPhaseStatement.{u} := by
  intro E _ _ _ _ _ μ _ B hs hn
  obtain ⟨e, b, hb, hr, hq⟩ := coordinates B hs hn
  obtain ⟨d, hd, he⟩ := integral_coordinates μ e
  refine ⟨d * factor b, mul_ne_zero hd (factor_ne hb), fun a ha hc => ?_⟩
  have h := diagonal_limit hb hr (ha.comp e.symm.contDiff) (hc.comp_homeomorph e.symm.toHomeomorph)
  rw [mul_assoc]
  simp only [Function.comp_apply, map_zero] at h
  apply (h.const_mul d).congr'
  filter_upwards with s
  rw [he]
  simp only [hq, ContinuousLinearEquiv.apply_symm_apply, map_smul]

end Langlands.Analysis
