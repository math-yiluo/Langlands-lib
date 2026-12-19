import Langlands.Endoscopy.Generic.CompactApproximation

/-! # Stability of factored compact types -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Hecke MeasureTheory Filter

universe g

namespace CompactType
variable {G : Type g} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure G}

/-- Decomposition in the two directions, with the character prescribed on each. -/
def Factored (C : CompactType μ) (U : Subgroup G) (χ : U →* ℂˣ) (P : Subgroup G) : Prop :=
  (∀ k : C.K, ∃ (u : U) (p : P), u.val ∈ C.K ∧ p.val ∈ C.K ∧
    k.val = u.val * p.val) ∧
  (∀ (u : U) (hu : u.val ∈ C.K), C.η ⟨u.val, hu⟩ = χ u) ∧
  ∀ (p : P) (hp : p.val ∈ C.K), C.η ⟨p.val, hp⟩ = 1

/-- The first factor grows and the second factor shrinks. -/
def Nested (C D : CompactType μ) (U P : Subgroup G) : Prop :=
  (∀ u : U, u.val ∈ C.K → u.val ∈ D.K) ∧
  ∀ p : P, p.val ∈ D.K → p.val ∈ C.K

/-- Agreement of a character with its conjugate on the common subgroup. -/
def Intertwines (C : CompactType μ) (x : G) : Prop :=
  ∀ k l : C.K, k.val * x = x * l.val → C.η k = C.η l

end CompactType

/-- A subgroup criterion for stabilization, with the exact convolution scalar
for inverse character tests normalized by Haar volumes. -/
def CompactStabilityStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (C : ℕ → CompactType μ) (U : Subgroup G) (χ : U →* ℂˣ) (P : Subgroup G),
    (∀ u : U, ∀ᶠ n in atTop, u.val ∈ (C n).K) →
    (∀ H : OpenSubgroup G, ∀ᶠ n in atTop, ∀ p : P, p.val ∈ (C n).K → p.val ∈ H) →
    (∀ᶠ n in atTop, (C n).Factored U χ P ∧ (∀ m ≥ n, (C n).Nested (C m) U P) ∧
      ∀ u : U, u.val ∈ (C (n+1)).K → (C n).Intertwines u.val → u.val ∈ (C n).K) →
    CompactType.Approximates C U χ ∧ CompactType.Stable C ∧
    ∀ᶠ n in atTop,
      TestFunction.convolution μ (C n).f
          (TestFunction.convolution μ (C (n+1)).f (C n).f) =
        ((μ.real (↑((C n).K ⊓ (C (n+1)).K) : Set G) : ℂ) /
          (μ.real ((C (n+1)).K : Set G) : ℂ)) • (C n).f

end Langlands.Endoscopy.Generic
