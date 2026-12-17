import Langlands.Endoscopy.Generic.CompactApproximation
import Langlands.BaseChange.TwistedCharacter.Basic

/-! # Twisted traces on Whittaker compact types -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory Filter Whittaker
open scoped Classical

universe g v

/-- The trace on compact character tests when Whittaker multiplicity is at
most one. The identity endomorphism gives the ordinary character. -/
def CompactTraceStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (U : Subgroup G) (χ : U →* ℂˣ) (C : ℕ → CompactType μ)
    (A : Module.End ℂ V) (s : ℂ),
    CompactType.Approximates C U χ → CompactType.Stable C →
    (∀ Ω ℓ : functionals U χ ρ, Ω.val ≠ 0 → ∃ b : ℂ, ℓ = b • Ω) →
    (∀ ℓ : functionals U χ ρ, ∀ v, ℓ.val (A v) = s * ℓ.val v) →
    (∀ᶠ n in atTop, ∀ v ∈ (C n).space ρ, A v ∈ (C n).space ρ) →
    ∀ᶠ n in atTop, BaseChange.twistedDistribution μ ρ hρ A (C n).f =
      if Nontrivial (functionals U χ ρ) then s else 0

end Langlands.Endoscopy.Generic
