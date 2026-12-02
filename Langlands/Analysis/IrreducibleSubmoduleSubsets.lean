import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Topology.Defs.Basic

/-!
# Irreducibility of a closed invariant subspace, restated for subsets

Let `P` be a submodule of a topological module `E` which is irreducible among the closed
submodules invariant under a family of maps `π a`. This module restates the irreducibility for
subsets: a closed invariant subset of `P` which contains `0` and is closed under addition and
scalar multiplication has at most one element or contains `P`. The module structure and the
topology of `E` are implicit arguments, determined by `P` and by the irreducibility hypothesis,
so that the statement applies to a submodule whatever instance path was used to elaborate its
module structure. See the paired Markdown.
-/

namespace Langlands.Analysis

/-- **Irreducibility for subsets.** -/
theorem subset_zero_or_superset_of_irreducible {R G E : Type*} {_ : Semiring R}
    {_ : AddCommMonoid E} {_ : Module R E} {_ : TopologicalSpace E} (π : G → E → E)
    (P : Submodule R E)
    (hPirr : ∀ Q : Submodule R E, Q ≤ P → IsClosed (Q : Set E) →
      (∀ a x, x ∈ Q → π a x ∈ Q) → Q = ⊥ ∨ Q = P)
    (T : Set E) (hTP : ∀ x ∈ T, x ∈ P) (hTc : IsClosed T) (hT0 : (0 : E) ∈ T)
    (hTadd : ∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) (hTsmul : ∀ (c : R) x, x ∈ T → c • x ∈ T)
    (hTinv : ∀ a x, x ∈ T → π a x ∈ T) :
    (∀ x ∈ T, ∀ y ∈ T, x = y) ∨ ∀ x ∈ P, x ∈ T := by
  let Q : Submodule R E :=
    { carrier := T
      add_mem' := fun ha hb => hTadd _ ha _ hb
      zero_mem' := hT0
      smul_mem' := fun c x hx => hTsmul c x hx }
  rcases hPirr Q hTP hTc hTinv with h | h
  · left
    intro x hx y hy
    have hx' : x ∈ Q := hx
    have hy' : y ∈ Q := hy
    rw [h] at hx' hy'
    rw [(Submodule.mem_bot R).mp hx', (Submodule.mem_bot R).mp hy']
  · right
    intro x hx
    rw [← h] at hx
    exact hx

end Langlands.Analysis
