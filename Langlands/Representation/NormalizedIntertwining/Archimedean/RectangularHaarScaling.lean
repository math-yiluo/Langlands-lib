import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.Representation.Archimedean.Induction
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Complex

/-!
# Archimedean Haar scaling on rectangular blocks

The pushforward by `x ↦ u⁻¹ x v` scales additive Haar measure on an `a × b`
block by `|det u|_F^b / |det v|_F^a`. The calculation uses the real determinant
and the normalized absolute value of the real or complex coefficient field.
-/

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Elementwise NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.HarmonicAnalysis

variable {F : Type*} [RCLike F]

private theorem abs_realAlgebraNorm (z : F) :
    |Algebra.norm ℝ z| = ‖z‖ ^ Module.finrank ℝ F := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := F) with h | h
  · let e : F ≃ₐ[ℝ] ℝ :=
      { RCLike.realRingEquiv h with
        commutes' := fun r => by simp }
    have hn : ‖e z‖ = ‖z‖ := (RCLike.realLinearIsometryEquiv h).norm_map z
    rw [← Algebra.norm_eq_of_algEquiv e z, Algebra.norm_self, e.toLinearEquiv.finrank_eq]
    simpa [Real.norm_eq_abs] using hn
  · let e : F ≃ₐ[ℝ] ℂ :=
      { RCLike.complexRingEquiv h with
        commutes' := fun r => by simp }
    have hn : ‖e z‖ = ‖z‖ := (RCLike.complexLinearIsometryEquiv h).norm_map z
    rw [← Algebra.norm_eq_of_algEquiv e z, Algebra.norm_complex_eq, e.toLinearEquiv.finrank_eq,
      Complex.finrank_real_complex]
    change |Complex.normSq (e z)| = ‖z‖ ^ 2
    rw [Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _), hn]

/-- Pushforward of additive Haar measure by two-sided multiplication on a rectangular block. -/
theorem map_rectangular_inverse_mul_addHaar [MeasurableSpace F] [BorelSpace F]
    {a b : ℕ} (u : GeneralLinear a F)
    (v : GeneralLinear b F) (μ : Measure (Matrix (Fin a) (Fin b) F)) [hμ : μ.IsAddHaarMeasure] :
    μ.map (fun x => ((u⁻¹ : GeneralLinear a F) : Matrix (Fin a) (Fin a) F) * x *
        (v : Matrix (Fin b) (Fin b) F)) =
      ((normalizedDeterminantAbs F a u : ℝ≥0) ^ b /
        (normalizedDeterminantAbs F b v : ℝ≥0) ^ a) • μ := by
  let e := mulMulEquiv ℝ u⁻¹ v
  let T : Matrix (Fin a) (Fin b) F →ₗ[ℝ] Matrix (Fin a) (Fin b) F := e
  change μ.map T = _
  have : ProperSpace F := FiniteDimensional.proper_rclike F F
  have hBorel : BorelSpace (Matrix (Fin a) (Fin b) F) :=
    inferInstanceAs (BorelSpace (Fin a → Fin b → F))
  have hT : LinearMap.det T ≠ 0 := by
    rw [show LinearMap.det T = (e.det : ℝ) from (LinearEquiv.coe_det e).symm]
    exact Units.ne_zero _
  rw [@Measure.map_linearMap_addHaar_eq_smul_addHaar _ _ _ _ hBorel _ μ hμ T hT]
  have hdet := det_restrictScalars_mul_mul
    ((u⁻¹ : GeneralLinear a F) : Matrix (Fin a) (Fin a) F) (v : Matrix (Fin b) (Fin b) F)
    T (fun _ => rfl)
  have hm : |LinearMap.det T| =
      (((normalizedDeterminantAbs F a u : ℝ≥0) : ℝ)⁻¹) ^ b *
        ((normalizedDeterminantAbs F b v : ℝ≥0) : ℝ) ^ a := by
    rw [hdet]
    simp only [Fintype.card_fin, abs_mul, abs_pow, abs_realAlgebraNorm,
      ← normalizedDeterminantAbs_apply, map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv]
  have hi : |(LinearMap.det T)⁻¹| =
      (((normalizedDeterminantAbs F a u : ℝ≥0) ^ b /
        (normalizedDeterminantAbs F b v : ℝ≥0) ^ a : ℝ≥0) : ℝ) := by
    rw [abs_inv, hm, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_pow,
      mul_inv_rev, inv_pow, inv_inv, div_eq_mul_inv, mul_comm]
  rw [hi, ENNReal.ofReal_coe_nnreal]
  rfl

end Langlands.NormalizedIntertwining.Archimedean
