import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Algebra.Group.Subgroup

/-! # Unfolding a compact test in two subgroup directions -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.Global.OpenCell

universe u v w z

/-- The periodized indicator integrated over two fundamental domains unfolds
along the two subgroup directions when all contributing terms have a unique
factorization through those subgroups. -/
def UnfoldingStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {U : Type v} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    {V : Type w} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    (Γ : Subgroup G) [Countable Γ] [DiscreteTopology Γ]
    (Δ : Subgroup U) [Countable Δ] (Λ : Subgroup V) [Countable Λ]
    (i : U →* G) (j : V →* G), Continuous i → Continuous j →
    ∀ (du : Measure U) [du.IsMulLeftInvariant] [SFinite du]
      (dv : Measure V) [dv.IsMulLeftInvariant] [SFinite dv]
      (S : Set U) (T : Set V), IsFundamentalDomain Δ S du → IsFundamentalDomain Λ T dv →
      IsCompact (closure S) → du S ≠ ∞ → IsCompact (closure T) → dv T ≠ ∞ →
    ∀ (K : Set G), IsCompact K →
    ∀ (a : G) {τ : Type z} [Countable τ] (b : τ → G) (φ : τ × Λ × Δ → Γ),
      Function.Injective φ →
      (∀ t l d, (φ (t,l,d) : G) = (j l)⁻¹ * b t * i d) →
      (∀ (g : Γ) (y : V) (x : U), (j y)⁻¹ * g.val * i x * a ∈ K → g ∈ Set.range φ) →
      (∫ h, ∫ x in S, (∑' g : Γ, K.indicator (fun _ => (1 : ℝ)) (h⁻¹ * g.val * i x * a))
          ∂du ∂((dv.restrict T).map j)) =
        ∑' t, (∫⁻ y, ∫⁻ x, K.indicator (fun _ => (1 : ℝ≥0∞)) ((j y)⁻¹ * b t * i x * a)
          ∂du ∂dv).toReal

end Langlands.Global.OpenCell
