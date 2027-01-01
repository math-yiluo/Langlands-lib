import Langlands.Analysis.Local.TwistedConjugationHaar
import Langlands.Analysis.Local.ModularCharacterTriviality

/-! # The volume factor of bijective radical displacement -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped NNReal ENNReal
set_option autoImplicit false
universe u
namespace Langlands.Stabilization.Geometric

/-- The factor restoring Haar measure after displacement by `α`. -/
def DisplacementVolume {U : Type u} [Group U] [TopologicalSpace U] [MeasurableSpace U]
    (α : U ≃ₜ* U) (J : ℝ≥0) : Prop :=
  0 < J ∧ ∀ (du : Measure U) [du.IsHaarMeasure],
    (J : ℝ≥0∞) • du.map (twistedConjugationMap α) = du

/-- On a unimodular group bijective displacement determines a single volume
factor. It is unchanged by a change of coordinates intertwining the actions. -/
def RadicalDisplacementStatement : Prop :=
  ∀ {U : Type u} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [T2Space U]
    [LocallyCompactSpace U] [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    (α : U ≃ₜ* U),
    ((∀ u : U, modularCharacter u = 1) → Function.Bijective (twistedConjugationMap α) →
      ∃! J, DisplacementVolume α J) ∧
    ∀ {J : ℝ≥0}, DisplacementVolume α J → ∀ (β γ : U ≃ₜ* U),
      (∀ u, γ (β u) = β (α u)) → DisplacementVolume γ J

end Langlands.Stabilization.Geometric
