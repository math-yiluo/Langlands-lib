import Langlands.Stabilization.Local.Weighted.Expansions.CyclicOrbit
import Langlands.Representation.Clifford.Coinduction
import Langlands.Representation.Clifford.Twist
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # The twist orbit in finite cyclic induction -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open Representation CyclicOrbit

universe u v

/-- The characters of the quotient act transitively on the constituents,
and all twists by those characters occur. -/
def CyclicOrbit.Decomposition.IsTwistOrbit {H : Type u} [Group H]
    {Y : Type v} [AddCommGroup Y] [Module ℂ Y] {π : Representation ℂ H Y}
    (C : Decomposition π) (K : Subgroup H) : Prop :=
  (∀ j k, ∃ χ : H →* ℂˣ, K ≤ χ.ker ∧
    Nonempty ((C.rep k).Equiv (Langlands.twist χ (C.rep j)))) ∧
  ∀ j (χ : H →* ℂˣ), K ≤ χ.ker →
    ∃ k, Nonempty ((C.rep k).Equiv (Langlands.twist χ (C.rep j)))

/-- Mackey decomposition for a cyclic quotient, before the choice of
a primitive character. The evaluation maps split on every constituent. -/
def CyclicInductionStatement : Prop :=
  ∀ {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (N : OpenSubgroup H)
    [N.toSubgroup.Normal] [N.toSubgroup.FiniteIndex] [IsCyclic (H ⧸ N.toSubgroup)]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ N.toSubgroup V),
    IsAdmissible σ → σ.IsIrreducible →
    let Q := σ.coind N.toSubgroup.subtype
    ∃ C : Decomposition Q, 0 < C.m ∧ C.IsTwistOrbit N.toSubgroup ∧
      ∀ j, IsAdmissible (C.rep j) ∧
        ∃ (T : (C.rep j).IntertwiningMap Q)
          (r : σ.IntertwiningMap ((C.rep j).comp N.toSubgroup.subtype)),
          Function.Injective T ∧ ∀ v, (T (r v)).val 1 = v

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.CyclicInductionStatement
