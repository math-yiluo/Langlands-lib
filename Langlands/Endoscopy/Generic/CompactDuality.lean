import Langlands.Endoscopy.Generic.CompactApproximation
import Langlands.Representation.Whittaker.GeneralizedCoefficientKernelStatement

/-! # Compact approximation and the Whittaker functional on the smooth dual -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis Hecke MeasureTheory Whittaker

universe g v

/-- A measure preserving involutive anti-automorphism fixes all distributions
transforming by the indicated left and right characters. -/
def WhittakerSymmetry {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] (μ : Measure G) (U : Subgroup G) (χ : U →* ℂˣ) : Prop :=
  ∃ τ : G ≃ₜ G, Function.Involutive τ ∧ (∀ a b, τ (a * b) = τ b * τ a) ∧
    MeasurePreserving τ μ μ ∧ ∀ T : Distribution G,
      (∀ (a b : U) f, T (TestFunction.leftTranslate a.val (TestFunction.rightTranslate b.val f)) =
        ((χ a : ℂ) * (χ b : ℂ)⁻¹) * T f) → Distribution.pushforward τ T = T

/-- Stable compact approximation gives a nonzero functional of the inverse
character on the smooth contragredient. With distribution symmetry this gives
uniqueness on the original representation. -/
def CompactDualityStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    [μ.IsMulRightInvariant] {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (_hρ : IsSmooth ρ)
    (U : Subgroup G) (χ : U →* ℂˣ) (C : ℕ → CompactType μ),
    CompactType.Approximates C U χ → CompactType.Stable C →
    (∀ ℓ : functionals U χ ρ, ℓ.val ≠ 0 →
      ∃ η : functionals U χ⁻¹ (smoothContragredient ρ), η.val ≠ 0) ∧
    (IsAdmissible ρ → ρ.IsIrreducible → WhittakerSymmetry μ U χ →
      ∀ ℓ₁ ℓ₂ : functionals U χ ρ, ℓ₁.val ≠ 0 → ∃! c : ℂ, ℓ₂ = c • ℓ₁)

end Langlands.Endoscopy.Generic
