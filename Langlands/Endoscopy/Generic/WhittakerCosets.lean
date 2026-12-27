import Langlands.Endoscopy.Generic.CompactDuality
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected

/-! # Whittaker uniqueness from the geometry of relevant double cosets -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis Hecke MeasureTheory Whittaker
universe g v

/-- A character preserving anti-involution and a compatibility condition
on the double cosets whose stabilizer acts trivially on the character. -/
def RelevantCosets {G : Type g} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (U : Subgroup G) (χ : U →* ℂˣ) : Prop :=
  ∃ τ : G ≃ₜ G, Function.Involutive τ ∧ (∀ a b, τ (a * b) = τ b * τ a) ∧
    MeasurePreserving τ μ μ ∧ (∀ a : U, ∃ b : U, b.val = τ a.val ∧ χ b = χ a) ∧
    ∀ x : G, (∀ a b : U, a.val * x * b.val = x → χ a * χ b = 1) →
      ∃ a b : U, a.val * τ x * b.val = x ∧ χ a * χ b = 1

/-- A single approximating sequence supplies the compact families for
distribution symmetry and, when stable, the inverse functional for uniqueness. -/
def WhittakerCosetsStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    [μ.IsMulRightInvariant] (U : Subgroup G) (χ : U →* ℂˣ) (C : ℕ → CompactType μ),
    IsClosed (U : Set G) → Continuous χ → CompactType.Approximates C U χ →
    RelevantCosets μ U χ → WhittakerSymmetry μ U χ ∧
      (CompactType.Stable C → ∀ {V : Type v} [AddCommGroup V] [Module ℂ V]
        (ρ : Representation ℂ G V), IsAdmissible ρ → ρ.IsIrreducible →
        ∀ ℓ₁ ℓ₂ : functionals U χ ρ, ℓ₁.val ≠ 0 → ∃! c : ℂ, ℓ₂ = c • ℓ₁)

end Langlands.Endoscopy.Generic
