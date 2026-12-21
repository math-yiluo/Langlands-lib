import Langlands.Endoscopy.Weighted.MassProduct
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! # Joint coordinates for the unipotent density -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v

/-- A coupling for equal masses, including the case of two infinite masses. -/
def EqualMassJointStatement : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {Y : Type v} [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν],
    μ Set.univ = ν Set.univ → ∃ π : Measure (X × Y), Joint μ ν π

/-- Keep the unipotent coordinate on a set of finite mass and realize its
density by the volume of a section in the auxiliary coordinate. -/
def DensitySectionStatement : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν μ : Measure X) (τ : Measure Y) [SigmaFinite ν] [SigmaFinite μ] [SigmaFinite τ],
    ν Set.univ = (μ.prod τ) Set.univ →
    ∀ (T : Set X) (K : Set Y), MeasurableSet T → MeasurableSet K → μ T ≠ ∞ → τ K ≠ ∞ →
    ∀ d : X → ℝ≥0∞, Measurable d → (d '' T).Countable → (∀ x ∈ T, d x ≤ τ K) →
    ((∀ y, τ {y} = 0) ∨ (∀ x ∈ T, d x = τ K)) → ν.restrict T = (μ.restrict T).withDensity d →
    ∃ (B : Set (X × Y)) (π : Measure (X × (X × Y))), MeasurableSet B ∧ B ⊆ T ×ˢ K ∧
      (∀ x ∈ T, τ {y | (x, y) ∈ B} = d x) ∧
      MeasurePreserving Prod.fst ((μ.prod τ).restrict B) (ν.restrict T) ∧ Joint ν (μ.prod τ) π ∧
      (∀ᵐ p ∂π, (p.1 ∈ T ↔ p.2 ∈ B) ∧ (p.1 ∈ T → p.1 = p.2.1))

def DensityCouplingStatement : Prop :=
  EqualMassJointStatement.{u, max u v} ∧ DensitySectionStatement.{u,v}

end Langlands.Endoscopy.Weighted.Unramified
