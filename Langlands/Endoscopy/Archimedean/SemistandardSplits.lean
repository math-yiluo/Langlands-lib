import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement

noncomputable section

open Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.Endoscopy.Archimedean

universe u v

/-- Semistandard full Levi subgroups are given by inclusion of split parts in
the opposite direction. Both the split parts and the Levi subgroups form finite sets. -/
def SemistandardSplitsStatement : Prop :=
  ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup A G} (P₀ : ParabolicPair R), P₀.IsMinimal →
    (∀ P : ParabolicPair R, P₀.leviSubgroup ≤ P.leviSubgroup ↔ P.splitPart ≤ P₀.splitPart) ∧
    {V | ∃ P : ParabolicPair R, P₀.leviSubgroup ≤ P.leviSubgroup ∧ P.splitPart = V}.Finite ∧
    {L | ∃ P : ParabolicPair R, P₀.leviSubgroup ≤ P.leviSubgroup ∧ P.leviSubgroup = L}.Finite

end Langlands.Endoscopy.Archimedean
