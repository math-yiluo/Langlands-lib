import Langlands.Representation.Smooth.Schur.Statement
import Mathlib.Topology.Algebra.Nonarchimedean.Basic

/-! # Lifting the central character in the restriction construction -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v

/-- A smooth central character on the ambient group agreeing with the action
on the intersection of the subgroup with the ambient centre. -/
def CentralCharacterLiftStatement : Prop :=
  ∀ {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [NonarchimedeanGroup H] (i : G →* H),
    _root_.Topology.IsEmbedding i →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V),
      IsAdmissible π → π.IsIrreducible →
      ∃ χ : Subgroup.center H →* ℂˣ, IsLocallyConstant (χ : Subgroup.center H → ℂˣ) ∧
        ∀ (z : Subgroup.center H) (g : G), z.val = i g → ∀ x : V, π g x = (χ z : ℂ) • x

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.CentralCharacterLiftStatement
