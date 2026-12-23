import Langlands.Theta.WeilIndex.Defs

/-! # Local Fourier pairing with a quadratic phase -/

namespace Langlands.Endoscopy.LieGlobal

open MeasureTheory HarmonicAnalysis Theta

universe u

/-- The local counterpart of the adelic half-phase identity. The Fourier
transform uses the indicated Haar measure, which can be arbitrary. -/
def LocalPhaseStatement : Prop :=
  ∀ {X : Type u} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [CompactOpenExhaustion X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    (q : X → ℂ), IsCharacterOfSecondDegree q →
    let b := secondDegreeBicharacter q
    (∀ f ∈ schwartzBruhatSubmodule X,
      Integrable (fun x => bicharacterFourier μ b f x * q x) μ ∧
      Integrable (fun x => f x * (q x)⁻¹) μ ∧
      (∫ x, bicharacterFourier μ b f x * q x ∂μ) =
        (Real.sqrt (bicharacterFourierConstant μ b) * weilIndex q) *
          ∫ x, f x * (q x)⁻¹ ∂μ) ∧
    ∃ L : AddSubgroup X, IsCompact (L : Set X) ∧ IsOpen (L : Set X) ∧
      (∀ x ∈ L, q x = 1) ∧
      let f := (L : Set X).indicator fun _ => (1 : ℂ)
      f ∈ schwartzBruhatSubmodule X ∧ (∫ x, f x * (q x)⁻¹ ∂μ) ≠ 0

end Langlands.Endoscopy.LieGlobal
