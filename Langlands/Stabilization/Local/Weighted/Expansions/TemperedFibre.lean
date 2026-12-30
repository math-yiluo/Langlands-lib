import Langlands.Stabilization.Local.Weighted.Expansions.CentralLp
import Langlands.Representation.Classification.Tempered

/-! # Temperedness and square integrability along the inner fibre -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open MeasureTheory
open scoped ENNReal

universe u v

/-- A representation with unitary central character and its admissible
restriction have the same smooth dual and the same integrability exponents. -/
def TemperedFibreStatement : Prop :=
  ∀ {G H D : Type u} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [T2Space G] [T2Space H] [LocallyCompactSpace G] [LocallyCompactSpace H]
    [SecondCountableTopology G] [SecondCountableTopology H]
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    [MeasurableSpace (H ⧸ Subgroup.center H)] [BorelSpace (H ⧸ Subgroup.center H)]
    {θ : G ≃* G} (A : TwistExtension θ H D), A.Untwists →
    Finite (D ⧸ (Subgroup.center H).map A.q) →
    (∀ g ∈ Subgroup.center G, θ g = g) →
    ∀ (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure]
      (ν : Measure (H ⧸ Subgroup.center H)) [ν.IsHaarMeasure]
      {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
      (c : UnitaryCentralCharacter ρ), IsAdmissible ρ → IsAdmissible (ρ.comp A.i) →
      smoothVectors ρ.dual = smoothVectors (Representation.dual (ρ.comp A.i)) ∧
      (∃ d : UnitaryCentralCharacter (ρ.comp A.i), ∀ p : ℝ≥0∞,
        (∀ (ℓ : SmoothDual ρ) (v : V), MemLp (c.coefficientNorm ℓ v) p ν) ↔
        ∀ (ℓ : SmoothDual (ρ.comp A.i)) (v : V), MemLp (d.coefficientNorm ℓ v) p μ) ∧
      (IsTemperedModCenter ρ ν ↔ IsTemperedModCenter (ρ.comp A.i) μ) ∧
      (IsSquareIntegrableModCenter ρ ν ↔ IsSquareIntegrableModCenter (ρ.comp A.i) μ)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.TemperedFibreStatement
