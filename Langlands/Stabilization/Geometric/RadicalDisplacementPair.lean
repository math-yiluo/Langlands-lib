import Langlands.Stabilization.Geometric.RadicalDisplacement
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.Analysis.Real.Sqrt

/-! # A symmetric radical volume for orbital induction -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped NNReal ENNReal
set_option autoImplicit false
universe u v
namespace Langlands.Stabilization.Geometric

/-- Geometric mean of the displacement factors for the two directions. -/
def SymmetricVolume {U : Type u} [Group U] [TopologicalSpace U] [MeasurableSpace U]
    (α : U ≃ₜ* U) (t : ℝ≥0) : Prop :=
  ∃ J K, DisplacementVolume α J ∧ DisplacementVolume α.symm K ∧ t = NNReal.sqrt (J * K)

/-- In the unimodular case the square root of the forward modulus
converts the inverse displacement volume to the symmetric one. The
latter is unchanged by inversion and transport between radicals. -/
def RadicalDisplacementPairStatement : Prop :=
  ∀ {U : Type u} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [T2Space U]
    [LocallyCompactSpace U] [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    (α : U ≃ₜ* U),
    ((∀ u : U, modularCharacter u = 1) → ∀ J, DisplacementVolume α J →
      DisplacementVolume α.symm (mulEquivHaarChar α.symm * J) ∧
      ∀ t, SymmetricVolume α t ↔ t = NNReal.sqrt (mulEquivHaarChar α.symm) * J) ∧
    (∀ t, SymmetricVolume α.symm t ↔ SymmetricVolume α t) ∧
    ∀ {V : Type v} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [T2Space V]
      [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
      (β : U ≃ₜ* V) (γ : V ≃ₜ* V), (∀ u, γ (β u) = β (α u)) →
      ∀ t, SymmetricVolume γ t ↔ SymmetricVolume α t

end Langlands.Stabilization.Geometric
