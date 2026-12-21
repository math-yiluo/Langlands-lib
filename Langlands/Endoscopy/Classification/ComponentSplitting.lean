import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # Marking the irreducible summands of a component group action -/

namespace Langlands.Endoscopy.Classification

universe g v o r i

/-- A finite abelian group acting by intertwiners on a finite sum of irreducible
admissible models admits a simultaneous splitting with the same list of models. -/
def ComponentSplittingStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {J : Type o} [Fintype J] {U : J → Type r}
    [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)]
    {τ : ∀ j, Representation ℂ G (U j)} (_ : Summands ρ τ)
    (_ : ∀ j, IsAdmissible (τ j)) (_ : ∀ j, (τ j).IsIrreducible)
    {A : Type i} [AddCommGroup A] [Finite A] (T : A → ρ.IntertwiningMap ρ),
    (∀ v, T 0 v = v) → (∀ a b v, T (a + b) v = T a (T b v)) →
    ∃ (S : Summands ρ τ) (χ : J → AddChar A ℂ),
      ∀ j a y, T a (S.inc j y) = χ j a • S.inc j y

end Langlands.Endoscopy.Classification
