import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Nilpotent.Defs

/-! # Finite simple quotient tests for nilpotence -/

universe u v

namespace Langlands

/-- A module of finite length has finitely many maximal submodules such that
every endomorphism with image in each selected submodule is nilpotent. -/
@[pp_with_univ]
def FiniteSimpleQuotientNilpotenceStatement (R : Type u) (M : Type v)
    [Ring R] [AddCommGroup M] [Module R M] [IsArtinian R M] [IsNoetherian R M] : Prop :=
  ∃ s : Finset {q : Submodule R M // IsCoatom q},
    ∀ f : Module.End R M, (∀ q ∈ s, LinearMap.range f ≤ q.val) → IsNilpotent f

end Langlands
