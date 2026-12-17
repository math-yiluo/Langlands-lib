import Langlands.Endoscopy.SL2Change
import Langlands.Endoscopy.TateRecoveryHaar
import Langlands.Endoscopy.TateRecoveryPadicZeta
import Langlands.LocalFactor.Abelian.ZetaConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Inversion in the SL₂ intertwining integral -/

open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian
open Langlands.Endoscopy.TateRecovery

namespace Langlands.Endoscopy.SL2

universe u

section

variable {F : Type u} [Field F]

private theorem chart_product_row (x b : F) :
    (chart x * chart b : G F) 1 0 = x ∧ (chart x * chart b : G F) 1 1 = x * b - 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, chart_matrix, Matrix.mul_apply, Fin.sum_univ_two,
    sub_eq_add_neg, add_comm]

variable [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]

private theorem absPower_inv (x : Fˣ) (s : ℂ) : absPower x⁻¹ s = absPower x (-s) := by
  unfold absPower
  rw [Units.val_inv_eq_inv_val, map_inv₀, Real.log_inv, Complex.ofReal_neg, mul_neg, neg_mul]

/-- The lower row gives the additive integrand, including the modulus shift by one. -/
private theorem test_chart_product (χ : Quasicharacter F) (s : ℂ)
    (φ : SchwartzBruhat F) (b : F) (x : Fˣ) :
    test χ s φ (chart (x : F) * chart b) =
      tateIntegrand (fun y => translate φ b (-y⁻¹)) χ⁻¹ (-s - 1) x := by
  obtain ⟨hc, hd⟩ := chart_product_row (x : F) b
  have he : (x : F)⁻¹ * ((x : F) * b - 1) = -(x : F)⁻¹ + b := by
    rw [mul_sub, inv_mul_cancel_left₀ x.ne_zero, mul_one, sub_eq_neg_add]
  have hn : (chart (x : F) * chart b : G F) 1 0 ≠ 0 := hc.trans_ne x.ne_zero
  have hi : (χ⁻¹ x : ℂ) = (χ x : ℂ)⁻¹ := Units.val_inv_eq_inv_val _
  rw [test, dite_eq_right hn]
  simp only [hc, hd, Units.mk0_val, absPower_inv, map_inv, Units.val_inv_eq_inv_val, he,
    show -(s + 1) = -s - 1 by ring, tateIntegrand, TateRecovery.translate, hi]
  ac_rfl

/-- With multiplicative measure, inversion and the sign recover the translated Tate test. -/
private theorem tateIntegrand_inversion (χ : Quasicharacter F) (s : ℂ)
    (φ : SchwartzBruhat F) (b : F) :
    tateIntegrand (fun y => translate φ b (-y⁻¹)) χ⁻¹ (-s) =
      fun x => (χ (-1) : ℂ) * tateIntegrand (translate φ b) χ s (-1 / x) := by
  funext x
  have hχ : (χ⁻¹ x : ℂ) = (χ (-1) : ℂ) * (χ (-1 / x) : ℂ) := by
    rw [← Units.val_mul, ← map_mul, div_eq_mul_inv, ← mul_assoc, neg_mul_neg, one_mul,
      one_mul, map_inv]
    rfl
  have hp : absPower (-1 / x) s = absPower x (-s) := by
    rw [div_eq_mul_inv, neg_one_mul, ← absPower_inv]
    simp only [absPower, Units.val_neg, AbsoluteValue.map_neg]
  simp only [tateIntegrand]
  rw [hχ, hp, div_eq_mul_inv, neg_one_mul, Units.val_neg, Units.val_inv_eq_inv_val]
  ac_rfl

end

/-- In the positive half-plane the open-chart integral is absolutely convergent
and equals the Tate integral of the translate times `χ (-1)`. -/
theorem changeOfVariables {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : F.TopologicalData) : ChangeOfVariablesStatement F T := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel F.Carrier
  let := borel F.Carrierˣ
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let : BorelSpace F.Carrierˣ := ⟨rfl⟩
  intro χ μ s hχ hs φ b
  have hb : translate φ b ∈ schwartzBruhatSubmodule F.Carrier :=
    ⟨φ.locallyConstant.comp_continuous (Homeomorph.addRight b).continuous,
      φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight b)⟩
  have hconv : ConvergesAt T (uniformizerUnit T) χ s := by
    rw [ConvergesAt, hχ, one_mul, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs)
      (Real.log_pos (by exact_mod_cast T.residueCardinality_gt_one))
  have hz := zeta_integrable T (uniformizerUnit T) (uniformizerUnit_ord T) χ μ
    ⟨translate φ b, hb⟩ s hconv
  obtain ⟨hTate, hZeta⟩ := padicZeta F T μ (translate φ b) χ s
  have hzero : test χ s φ (chart 0 * chart b) = 0 := by
    rw [test, dite_eq_left (chart_product_row 0 b).1]
  obtain ⟨hChart, hIntegral⟩ := tateIntegral_to_additive μ (fun y => translate φ b (-y⁻¹)) χ⁻¹ (-s)
    (fun x => test χ s φ (chart x * chart b)) hzero (test_chart_product χ s φ b)
  have := LocalFieldTopology.t2Space F.Carrier
  have := LocalFieldTopology.secondCountableTopology F.Carrier
  have := LocalFieldTopology.units_locallyCompactSpace F.Carrier
  have : SecondCountableTopology F.Carrierˣ := Units.isEmbedding_val₀.secondCountableTopology
  have : (multiplicativeMeasure μ).IsHaarMeasure := multiplicativeHaar F.Carrier μ
  rw [tateIntegrand_inversion] at hChart hIntegral
  refine ⟨hChart.mp ?_, hz, ?_⟩
  · exact ((hTate.mpr hz).comp_div_left (-1)).const_mul _
  · unfold intertwine
    rw [← hIntegral, integral_const_mul, integral_div_left_eq_self, hZeta]

end Langlands.Endoscopy.SL2
