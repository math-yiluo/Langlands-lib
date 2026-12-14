import Langlands.BaseChange.Unitary.SimilitudeScalarTestPair
import Langlands.HarmonicAnalysis.TorusFourierInversion

/-! # Comparison of continuous functions by scalar norm characters -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.BaseChange.Unitary
open Function MeasureTheory Langlands.HarmonicAnalysis.TorusFourier
open private integral_starCharacter_pullback_eq_zero isOpenQuotientMap_of_surj
  from Langlands.BaseChange.Unitary.SimilitudeScalarTestPair

variable {J : Type} [Fintype J]

/-- The character whose conjugate gives the positive exponent in `torusFourierCoeff`. -/
def inverseTorusCharacter (n : J → ℤ) : (J → Circle) →ₜ* Circle where
  toFun z := (∏ j, z j ^ n j)⁻¹
  map_one' := by simp
  map_mul' := by intro x y; simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib, mul_inv]
  continuous_toFun := (continuous_finsetProd _ fun j _ => (continuous_apply j).zpow _).inv

private theorem star_inverseTorusCharacter (n : J → ℤ) (z : J → Circle) :
    star (inverseTorusCharacter n z : ℂ) = torusCharacter n z := by
  rw [show star (inverseTorusCharacter n z : ℂ) = ((inverseTorusCharacter n z)⁻¹ : Circle)
    from (Circle.coe_inv_eq_conj _).symm]
  change Circle.coeHom ((∏ j, z j ^ n j)⁻¹)⁻¹ = _
  rw [inv_inv, map_prod]
  rfl

/-- For characters descending along a surjection, compare the coefficients
with the lower ones. The other coefficients must vanish. -/
theorem eq_mul_pullback_of_character_integrals
    {Y : Type} [CommGroup Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (N : (J → Circle) →ₜ* Y) (hN : Surjective N)
    (μ : Measure (J → Circle)) [μ.IsHaarMeasure] (ν : Measure Y) (hμ : Measure.map N μ = ν)
    (u : C(J → Circle, ℂ)) (v : C(Y, ℂ)) (c : ℂ)
    (hdesc : ∀ ζ : Y →ₜ* Circle, (∫ x, star (ζ (N x) : ℂ) * u x ∂μ) =
      c * ∫ y, star (ζ y : ℂ) * v y ∂ν)
    (hzero : ∀ χ : (J → Circle) →ₜ* Circle, (¬ ∃ ζ : Y →ₜ* Circle, χ = ζ.comp N) →
      (∫ x, star (χ x : ℂ) * u x ∂μ) = 0) :
    ∀ x, u x = c * v (N x) := by
  have hχ (χ : (J → Circle) →ₜ* Circle) : (∫ x, star (χ x : ℂ) * u x ∂μ) =
      c * ∫ x, star (χ x : ℂ) * v (N x) ∂μ := by
    by_cases h : ∃ ζ : Y →ₜ* Circle, χ = ζ.comp N
    · obtain ⟨ζ, rfl⟩ := h
      rw [show (∫ x, star ((ζ.comp N) x : ℂ) * u x ∂μ) = _ from hdesc ζ, ← hμ]
      apply congrArg (c * ·)
      exact integral_map_of_stronglyMeasurable N.continuous.measurable
          (((continuous_star.comp (continuous_subtype_val.comp ζ.continuous)).mul
            v.continuous).stronglyMeasurable)
    · rw [hzero χ h, integral_starCharacter_pullback_eq_zero N
        (isOpenQuotientMap_of_surj N hN) μ χ h v, mul_zero]
  let F (x : J → Circle) := u x - c * v (N x)
  have he : F = 0 := by
    refine eq_zero_of_torusFourierCoeff_eq_zero μ (u.continuous.sub
      (continuous_const.mul (v.continuous.comp N.continuous))) fun n => ?_
    have h := hχ (inverseTorusCharacter n)
    simp_rw [star_inverseTorusCharacter, mul_comm (torusCharacter n _)] at h
    simp only [torusFourierCoeff, F, sub_mul, mul_assoc]
    rw [integral_sub (integrable_mul_torusCharacter μ u.continuous n)
      ((integrable_mul_torusCharacter μ (f := fun x => v (N x)) (v.continuous.comp N.continuous) n).const_mul c),
      integral_const_mul, h, sub_self]
  exact fun x => sub_eq_zero.mp (congrFun he x)

end Langlands.BaseChange.Unitary
