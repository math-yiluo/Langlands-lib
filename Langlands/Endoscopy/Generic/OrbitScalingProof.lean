import Langlands.Endoscopy.Generic.OrbitScaling
import Langlands.Analysis.Local.QuotientAutomorphismProof

/-! # A change of variables on the left quotient -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Tempered MulAction
open QuotientIntegration ActionOrbital
open scoped NNReal ENNReal

/-- The stabilizer-to-group Haar modulus ratio gives square homogeneity of the
original quotient orbital distribution. -/
theorem orbitScaling.{g} : OrbitScalingStatement.{g} := by
  intro F _ _ _ _ G _ _ _ _ _ _ _ _ μ _ Y _ _ _ _ _ _ _ _ x D d hq hm t f
  let := t2Space_of_finiteDimensional F Y
  let S := stabilizer G x
  have hS : IsClosed (S : Set G) :=
    isClosed_eq (continuous_id.smul (continuous_const (y := x))) continuous_const
  let : LocallyCompactSpace S := hS.locallyCompactSpace
  let : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology (S : Set G)
  obtain ⟨m, bm, ν, ⟨ms, bs, mm, ds, hd, hr, hc⟩, -, hD⟩ := hq
  obtain ⟨u, α, hu, ha, h, hmod⟩ := hm t
  let φ := quotientAutomorphism S α h
  have hmap := hc.map_quotientAutomorphism S hS α h
  change Measure.map φ ν = ((mulEquivHaarChar (subgroupAutomorphism S α h) /
    mulEquivHaarChar α : ℝ≥0) : ℝ≥0∞) • ν at hmap
  rw [hmod] at hmap
  have hu' : u⁻¹ • x = (t ^ 2)⁻¹ • x := by
    apply (MulAction.injective u)
    change u • u⁻¹ • x = u • (t ^ 2)⁻¹ • x
    rw [smul_inv_smul, smul_comm u, hu, inv_smul_smul]
  have hf (q : LeftQuotient S) : orbitFunction G x (scalarDilation (t ^ 2) f) q =
      orbitFunction G x f (rightTranslate S u (φ q)) := by
    induction q using Quotient.inductionOn with
    | _ g =>
      change f ((t ^ 2)⁻¹ • (g⁻¹ • x)) = f ((α g * u)⁻¹ • x)
      rw [ha, mul_assoc, inv_mul_cancel, mul_one, mul_inv_rev, mul_smul, hu', smul_comm g⁻¹]
  rw [hD, hD f]
  change (∫ q, orbitFunction G x (scalarDilation (t ^ 2) f) q ∂ν) =
    _ * ∫ q, orbitFunction G x f q ∂ν
  simp_rw [hf]
  have hp : (∫ q, orbitFunction G x f (rightTranslate S u (φ q)) ∂ν) =
      ∫ q, orbitFunction G x f (rightTranslate S u q) ∂Measure.map φ ν :=
    (integral_map_equiv φ.toMeasurableEquiv
      (fun q => orbitFunction G x f (rightTranslate S u q))).symm
  have ht := (hc.right_invariant u).integral_comp
    (rightTranslate S u).toMeasurableEquiv.measurableEmbedding (orbitFunction G x f)
  rw [hp, hmap, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul, ht]
  simp only [NNReal.coe_pow, Complex.ofReal_pow, dilationRadius]

end Langlands.Endoscopy.Generic
