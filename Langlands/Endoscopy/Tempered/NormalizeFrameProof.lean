import Langlands.Endoscopy.Tempered.NormalizeFrameStatement
import Langlands.HarmonicAnalysis.HaarLine.Quotient

/-! # Rescaling a compatible quotient and its orbital term -/

noncomputable section
open scoped NNReal
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure HarmonicAnalysis QuotientIntegration MulAction ActionOrbital

theorem normalizeFrame : NormalizeFrameStatement := by
  intro G _ _ _ _ _ μ Y _ _ B _ _ _ T e C db a ha ht
  let _ := T.space
  let _ := T.borel
  obtain ⟨m,bo,mm,dh,ih,ir,hco,V,hV,hv⟩ := ht
  have hhaar : (a⁻¹ • dh).IsHaarMeasure := IsHaarMeasure.nnreal_smul dh (inv_ne_zero ha)
  have hco' : IsCompatible (stabilizer G T.x) μ (a⁻¹ • dh) (a • T.ν) := by
    simpa only [one_smul, one_div, inv_inv] using hco.smul_smul one_ne_zero (inv_ne_zero ha)
  let U : OrbitTerm μ Y := {
    x := T.x
    weight := T.weight / (a : ℂ)
    space := T.space
    borel := T.borel
    ν := a • T.ν
    compatible := ⟨m,bo,mm,_,hhaar,inferInstance,hco'⟩
    integrable := fun φ => (T.integrable φ).smul_measure_nnreal }
  have hi : U.integral = (a : ℂ) • T.integral := by
    apply LinearMap.ext
    intro φ
    change orbitalIntegral G T.x (a • T.ν) φ = (a : ℂ) * orbitalIntegral G T.x T.ν φ
    rw [orbitalIntegral, orbitalIntegral, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul]
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  refine ⟨U,rfl,rfl,?_,rfl,hi,?_⟩
  · refine ⟨m,bo,mm,_,hhaar,inferInstance,hco',V,hV,fun S hS ho hc => ?_⟩
    rw [measureReal_nnreal_smul_apply, Complex.ofReal_mul, hv S hS ho hc, NNReal.coe_inv,
      Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hac]
  · rw [hi, smul_smul, show U.weight = T.weight / (a : ℂ) from rfl, div_mul_cancel₀ _ hac]

end Langlands.Endoscopy.Tempered
