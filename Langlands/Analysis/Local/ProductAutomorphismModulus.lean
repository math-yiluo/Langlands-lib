import Langlands.HarmonicAnalysis.FiniteProductMeasureScaling
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-! # Haar modulus of an automorphism in finite product coordinates -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open MeasureTheory MeasureTheory.Measure
open scoped NNReal BigOperators

universe uI uG uH

variable {ι : Type uI} [Fintype ι] {G : ι → Type uG} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- The Haar modulus multiplies across the coordinates of a finite product automorphism. -/
theorem mulEquivHaarChar_eq_prod_of_coordinates
    (e : (∀ i, G i) ≃ₜ* H) (a : H ≃ₜ* H) (b : ∀ i, G i ≃ₜ* G i)
    (h : ∀ x, a (e x) = e (fun i => b i (x i))) :
    mulEquivHaarChar a = ∏ i, mulEquivHaarChar (b i) := by
  let ν (i : ι) : Measure (G i) := MeasureTheory.Measure.haar
  let μ : Measure (∀ i, G i) := Measure.pi ν
  let η : Measure H := μ.map e
  let c (i : ι) := mulEquivHaarChar (b i)
  let Φ (x : ∀ i, G i) (i : ι) := b i (x i)
  have : ∀ i, (ν i).IsHaarMeasure := fun _ => inferInstance
  have : ∀ i, SigmaFinite (ν i) := fun _ => inferInstance
  have : ∀ i, (ν i).Regular := fun _ => inferInstance
  let : BorelSpace (∀ i, G i) := Pi.borelSpace
  have : ∀ i, ((ν i).map (b i)).IsHaarMeasure := fun i => (b i).isHaarMeasure_map (ν i)
  have : ∀ i, SigmaFinite ((ν i).map (b i)) := fun _ => inferInstance
  have : η.IsHaarMeasure := e.isHaarMeasure_map μ
  have : η.Regular := inferInstance
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i =>
    (b i).continuous.measurable.comp (measurable_pi_apply i)
  have hf : μ.map Φ = Measure.pi (fun i => (ν i).map (b i)) := by
    change (Measure.pi ν).map (fun x i => b i (x i)) = _
    exact Measure.pi_map_pi (fun i => (show Measurable (b i : G i → G i) from
      (b i).continuous.measurable).aemeasurable)
  have hprod : (∏ i, c i) • μ.map Φ = μ := by
    rw [hf, ← pi_nnreal_smul]
    exact congrArg Measure.pi (funext fun i => mulEquivHaarChar_smul_map (ν i) (b i))
  have hcoord : a ∘ e = e ∘ Φ := funext h
  have hscale : (∏ i, c i) • η.map a = η := by
    change (∏ i, c i) • (μ.map e).map a = μ.map e
    have he : Measurable (e : (∀ i, G i) → H) := e.continuous.measurable
    have ha : Measurable (a : H → H) := a.continuous.measurable
    rw [Measure.map_map ha he, hcoord, ← Measure.map_map he hΦ, ← Measure.map_smul _ he.aemeasurable, hprod]
  rw [mulEquivHaarChar_eq η a]
  have hs := haarScalarFactor_smul (η.map a) (η.map a) (c := ∏ i, c i)
  rw! [hscale] at hs
  simpa only [haarScalarFactor_self, smul_eq_mul, mul_one, c] using hs

end Langlands.HarmonicAnalysis
