import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-! # Haar scaling under a finite product of automorphisms -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace Langlands.HarmonicAnalysis

universe uI uG

variable {ι : Type uI} {G : ι → Type uG} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

/-- The continuous automorphism acting separately in every coordinate. -/
def piAutomorphism (a : ∀ i, G i ≃ₜ* G i) : (∀ i, G i) ≃ₜ* (∀ i, G i) where
  toMulEquiv := MulEquiv.piCongrRight (fun i => (a i).toMulEquiv)
  continuous_toFun := continuous_pi fun i => (a i).continuous.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i => (a i).symm.continuous.comp (continuous_apply i)

variable [Fintype ι] [∀ i, LocallyCompactSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, T2Space (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]

/-- The Haar modulus of a finite product automorphism is the product of its
coordinate Haar moduli. -/
theorem haarChar_piAutomorphism (a : ∀ i, G i ≃ₜ* G i) :
    mulEquivHaarChar (piAutomorphism a) = ∏ i, mulEquivHaarChar (a i) := by
  let μ (i : ι) : Measure (G i) := haar
  let ν (i : ι) := (μ i).map (a i)
  let c (i : ι) := mulEquivHaarChar (a i)
  let μprod : Measure (∀ i, G i) := Measure.pi μ
  have hν (i : ι) : IsHaarMeasure (ν i) := (a i).isHaarMeasure_map (μ i)
  have hνσ (i : ι) : SigmaFinite (ν i) := inferInstance
  have hMap : μprod.map (piAutomorphism a) = Measure.pi ν :=
    Measure.pi_map_pi (fun i => (a i).continuous.measurable.aemeasurable)
  have hscaleFactor (i : ι) : c i • ν i = μ i := mulEquivHaarChar_smul_map (μ i) (a i)
  have hscale : (∏ i, c i) • μprod.map (piAutomorphism a) = μprod := by
    rw [hMap]
    symm
    apply Measure.pi_eq
    intro s _
    rw [Measure.coe_nnreal_smul_apply, Measure.pi_pi, ENNReal.ofNNReal_finsetProd, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ =>
      (congrArg (fun m : Measure (G i) => m (s i)) (hscaleFactor i)).trans rfl
  rw [mulEquivHaarChar_eq μprod]
  have hs := haarScalarFactor_smul (μprod.map (piAutomorphism a))
    (μprod.map (piAutomorphism a)) (c := ∏ i, c i)
  rw! [hscale] at hs
  simpa using hs

end Langlands.HarmonicAnalysis
