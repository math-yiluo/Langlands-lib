import Langlands.Representation.NormalizedIntertwining.Archimedean.PositiveIntertwiningConvergence

/-! # Integrability of archimedean spherical weights over `U ∩ w U⁻ w⁻¹`

For `F = ℝ` or `ℂ`, a permutation `w` and a real vector `e`, the spherical weight
`φ_e(b κ) = ∏_p ‖b_(p p)‖ ^ e_p` of `w⁻¹ a`, for `a` in `U ∩ w U⁻ w⁻¹` in its inversion
coordinates, is integrable for every additive Haar measure as soon as `e_i - e_j > [F : ℝ] (j - i)`
at the inversions `(i, j)` of `w`: this is the archimedean Gindikin–Karpelevich convergence
`Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining.positiveIntegral_spherical_lt_top`,
restated for the complex-valued Bochner integral.
-/

noncomputable section

open MeasureTheory Module
open scoped ENNReal

namespace Langlands.Global.ArchimedeanSphericalWeightIntegrability

open Langlands.GeneralLinear Langlands.NormalizedIntertwining.Archimedean
open SphericalWeight PositiveIntertwining

variable {m : ℕ}

/-- The archimedean Gindikin–Karpelevich convergence, for the Bochner integral. -/
theorem integrable_sphericalWeight {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] {e : Fin (m + 1) → ℝ} {w : Equiv.Perm (Fin (m + 1))}
    (he : RootCondition F w e) :
    Integrable (fun X : InversionRoot w → F =>
      ((sphericalWeight e ((permutation (m + 1) F w)⁻¹ *
        ((inversionCoordinates w).symm X).val) : ℝ) : ℂ)) (Measure.pi fun _ => μ) := by
  have hlt := positiveIntegral_spherical_lt_top μ w he 1
  simp only [positiveIntegral, mul_one] at hlt
  have hcont : Continuous fun X : InversionRoot w → F =>
      sphericalWeight e ((permutation (m + 1) F w)⁻¹ * ((inversionCoordinates w).symm X).val) :=
    (continuous_sphericalWeight e).comp (continuous_const.mul
      (continuous_subtype_val.comp (inversionCoordinates w).symm.continuous))
  refine ⟨(Complex.continuous_ofReal.comp hcont).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_eq_of_lt (lintegral_congr fun X => ?_) hlt
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sphericalWeight_pos e _).le]

/-- At a real place the convergence condition is `s_i - s_j > j - i`. -/
theorem rootCondition_real {s : Fin (m + 1) → ℝ} {w : Equiv.Perm (Fin (m + 1))}
    (hs : ∀ i j : Fin (m + 1), i < j → w j < w i → ((j : ℕ) : ℝ) - (i : ℕ) < s i - s j) :
    RootCondition ℝ w s := by
  intro i j hij hw
  rw [finrank_self, Nat.cast_one, one_mul]
  exact hs i j hij hw

/-- At a complex place the exponent is `2 s`, and the convergence condition is again
`s_i - s_j > j - i`. -/
theorem rootCondition_complex {s : Fin (m + 1) → ℝ} {w : Equiv.Perm (Fin (m + 1))}
    (hs : ∀ i j : Fin (m + 1), i < j → w j < w i → ((j : ℕ) : ℝ) - (i : ℕ) < s i - s j) :
    RootCondition ℂ w (fun i => 2 * s i) := by
  intro i j hij hw
  rw [Complex.finrank_real_complex, Nat.cast_ofNat]
  have := hs i j hij hw
  linarith

end Langlands.Global.ArchimedeanSphericalWeightIntegrability
