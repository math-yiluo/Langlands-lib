import Langlands.Stabilization.Geometric.ParabolicConjugacyMeasure
import Langlands.Stabilization.Geometric.OrbitalMeasureExpansion

/-! # Induction from a conjugacy class on a smaller Levi height domain -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.Aubert.General Topology

set_option autoImplicit false

universe u v

namespace Langlands.Stabilization.Geometric

/-- The orbital integral on the smaller domain applied to a constant term is
represented by an invariant measure. Finite unions of classes carry this measure
exactly when they contain almost all of the single radical translate. -/
def ParabolicOrbitalMeasureStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {P M U K : Subgroup G} [LocallyCompactSpace M] [LocallyCompactSpace U]
    (h : IsSemidirectDecomposition P M U), Continuous h.projection → IsClosed (P : Set G) →
    IsCompact (K : Set G) → (∀ g : G, ∃ p : P, ∃ k ∈ K, (p : G) * k = g) →
    (∀ m : M, modularCharacter m = 1) → (∀ u : U, modularCharacter u = 1) →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
      (du : Measure U) [du.IsHaarMeasure] (dk : Measure K) [dk.IsHaarMeasure]
      {L : Type v} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
      [LocallyCompactSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
      (j : L →* M), IsClosedEmbedding j →
      (∀ m : M, ∃ l : L, ∀ a : L, m⁻¹ * j a * m = j (l⁻¹ * a * l)) →
      ∀ (x : L) (q : OrbitalLift.QuotientMeasure x) [IsFiniteMeasureOnCompacts q.image],
        let ρ := parabolicMeasure (q.image.map j) du dk
        IsFiniteMeasureOnCompacts ρ ∧ ConjugacyInvariant ρ ∧
        (∀ s : Finset G, (∀ᵐ a ∂ρ, ∃ b ∈ s, IsConj b a) ↔
          ∀ᵐ u : U ∂du, ∃ b ∈ s, IsConj b ((j x : G) * (u : G))) ∧
        (∀ f : G → ℂ, Integrable f ρ → (∫ a, f a ∂ρ) =
          q.eval (fun l => ∫ u : U, ∫ k : K,
            f ((k : G)⁻¹ * ((j l : G) * (u : G)) * (k : G)) ∂dk ∂du))

end Langlands.Stabilization.Geometric
