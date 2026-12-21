import Langlands.Stabilization.Spectral.ProperCoefficient

/-! # Conversion of the proper Levi coefficients -/

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.TraceFormula.TwistedDiscrete.ProperLevi LeviWeyl
open scoped CategoryTheory.MonObj

private theorem weight_conversion {g k m w : ℕ} (hg : 0 < g) (hc : g = k * m * w)
    {t : ℝ} (ht : 0 < t) :
    0 < (w : ℝ)⁻¹ * t ∧ (w : ℝ)⁻¹ * t = (k : ℝ) * (m * (g : ℝ)⁻¹ * t) := by
  have hw : 0 < w := pos_of_mul_pos_right (hg.trans_eq hc) (Nat.zero_le _)
  have hg' : (g : ℝ) ≠ 0 := by positivity
  have hw' : (w : ℝ) ≠ 0 := by positivity
  have h : (g : ℝ) = k * (m : ℝ) * w := by exact_mod_cast hc
  constructor
  · positivity
  · field_simp
    rw [h]
    ring

/-- Every representative gives the class coefficient. With the Weyl count, this is the
positive product of the orbit size and the weight per semistandard Levi. -/
theorem properCoefficient : ProperCoefficientStatement := by
  intro F _ _ G _ _ _ D M _ _ X θ q d hd
  have hdet : (leviDatum X θ).classDet q.val = (leviDatum X θ).det d.val := by
    rw [← hd, LeviDatum.classDet_mk]
  constructor
  · rw [LeviDatum.coefficient, hdet, mwWeight, normalizerOrder, nat_card_weylGroup]
    rfl
  · intro count
    have hg : 0 < ambientOrder X := Nat.card_pos
    have ht : 0 < inverseLeviDet X θ d.val := by
      have hreg := q.property
      rw [hdet] at hreg
      exact inv_pos.mpr (abs_pos.mpr hreg)
    exact weight_conversion hg (count X).2 ht

end Langlands.Stabilization.Spectral
