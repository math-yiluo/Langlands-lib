import Langlands.Representation.Smooth.Schur.Statement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index

/-! # Multiplicity one for restriction across a finite cyclic quotient -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v

/-- The cyclic restriction step for an irreducible admissible Levi
representation in III.2.4. The commutant of the restriction is
commutative and the summands are pairwise disjoint. -/
def CyclicCommutantStatement : Prop :=
  ∀ {H : Type u} [Group H] [TopologicalSpace H] (N : Subgroup H)
    [N.Normal] [N.FiniteIndex] [IsCyclic (H ⧸ N)]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V),
    IsAdmissible ρ → ρ.IsIrreducible →
    (∀ S T : Representation.IntertwiningMap (ρ.comp N.subtype) (ρ.comp N.subtype),
      ∀ v, S (T v) = T (S v)) ∧
    ∃ (m : ℕ) (W : Fin m → Subrepresentation (ρ.comp N.subtype)),
      (∀ j, (W j).toRepresentation.IsIrreducible) ∧
      iSupIndep (fun j => (W j).toSubmodule) ∧ (⨆ j, (W j).toSubmodule) = ⊤ ∧
      ∀ j k, j ≠ k → ∀ f : (W j).toRepresentation.IntertwiningMap (W k).toRepresentation, f = 0

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.CyclicCommutantStatement
