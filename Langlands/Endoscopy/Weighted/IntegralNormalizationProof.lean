import Langlands.Endoscopy.Weighted.IntegralNormalization
import Langlands.Endoscopy.Weighted.WeightTransportProof
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Scaling weighted integrals on a common left quotient -/

namespace Langlands.Endoscopy.Weighted

open MeasureTheory QuotientIntegration
open scoped NNReal

universe u v w z

/-- Compatible quotient measures contribute the ambient multiplier divided by the
stabilizer multiplier. The remaining factors scale the entire integrand. -/
theorem integralNormalization : IntegralNormalizationStatement.{u,v,w,z} := by
  intro G _ _ _ _ _ _ H hH _ _ _ _ dg dg' _ _ dh dh' _ _ _ _ ν ν' hν hν' a h _ hh hdg hdh
  have hquot : ν' = (a / h) • ν := by
    rw [div_eq_mul_inv, mul_comm a, mul_smul, ← hν.smul_eq_smul hH hν' hdg hdh,
      inv_smul_smul₀ hh.ne']
  refine ⟨hquot, ?_⟩
  intro I _ V _ _ _ _ _ W _ _ _ _ _ μ _ μ' _ e c b r hc _ hr hμ Y t f hf Y' f'
  let k : ℂ := ((c : ℝ) * (b : ℝ) * r ^ Module.finrank ℝ V : ℝ)
  have hprod : arthurIntegrand μ' Y' f' = fun x => k * arthurIntegrand μ Y f x := by
    funext x
    simp only [arthurIntegrand, Y', f', weightTransport μ μ' e c hc hμ r hr (t x) (Y x),
      k, Complex.ofReal_mul]
    ac_rfl
  rw [hquot]
  constructor
  · rw [hprod]
    exact (hf.const_mul k).smul_measure_nnreal
  · unfold arthurIntegral
    rw [hprod, integral_smul_nnreal_measure, integral_const_mul, NNReal.smul_def,
      Complex.real_smul, NNReal.coe_div]
    simp only [normalizationFactor, k, Complex.ofReal_mul, mul_assoc]

end Langlands.Endoscopy.Weighted
