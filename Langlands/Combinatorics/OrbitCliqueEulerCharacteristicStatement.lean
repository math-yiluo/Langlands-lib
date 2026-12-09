import Mathlib.Algebra.Order.Group.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Lattice

/-! # The clique Euler characteristic of the orbits of a contracting automorphism

Let `P` be a nonempty join-semilattice and `σ` an order automorphism of `P` with `σ x < x` for
every `x`,
such that every `x` is pushed below every `y` by some power of `σ`. Two orbits of the powers of
`σ` are adjacent when they have representatives `y < x` with `σ x < y`. This module defines the
orbits (`orbitSetoid`), the adjacency (`OrbitAdjacent`) and the Euler characteristic of the
clique complex of a relation on a finite type (`cliqueEulerCharacteristic`), and states that the
clique Euler characteristic of the orbit adjacency is `1` when there are finitely many orbits
(`OrbitCliqueEulerCharacteristicStatement`). The module states the proposition and does not
prove it.
-/

noncomputable section

open Finset

namespace Langlands.Combinatorics

universe u v

section Orbits

variable {P : Type u} [Preorder P]

/-- The orbit relation of the integer powers of an order automorphism `σ`: `x` is related to
`y` when `y = σ^k x` for some integer `k`. -/
def orbitSetoid (σ : P ≃o P) : Setoid P where
  r x y := ∃ k : ℤ, (σ ^ k) x = y
  iseqv :=
    { refl := fun x => ⟨0, by simp⟩
      symm := fun {x y} ⟨k, h⟩ => ⟨-k, by
        rw [← h, ← RelIso.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, RelIso.one_apply]⟩
      trans := fun {x y z} ⟨k, h⟩ ⟨l, h'⟩ => ⟨l + k, by
        rw [zpow_add, RelIso.mul_apply, h, h']⟩ }

/-- Two orbits `o` and `o'` of the powers of `σ` are adjacent when they have representatives
`x ∈ o` and `y ∈ o'` with `y < x` and `σ x < y`. -/
def OrbitAdjacent (σ : P ≃o P) (o o' : Quotient (orbitSetoid σ)) : Prop :=
  ∃ x y : P, Quotient.mk _ x = o ∧ Quotient.mk _ y = o' ∧ y < x ∧ σ x < y

end Orbits

/-- The Euler characteristic of the clique complex of a relation `adj` on a finite type: the sum
of `(-1)^(|S| - 1)` over the nonempty finite sets `S` whose distinct elements are pairwise
related. -/
def cliqueEulerCharacteristic {α : Type v} [Fintype α] (adj : α → α → Prop) : ℤ :=
  open Classical in
  ∑ S ∈ (univ : Finset α).powerset.filter
      (fun S : Finset α => S.Nonempty ∧ (↑S : Set α).Pairwise adj),
    (-1 : ℤ) ^ (S.card - 1)

/-- **The orbit clique complex has Euler characteristic one.** Let `P` be a nonempty
join-semilattice and `σ` an order automorphism of `P` with `σ x < x` for all `x`, such that for
all `x` and `y` some power `σ^k x` with `k : ℕ` lies below `y`. If the powers of `σ` have
finitely many orbits, the clique complex of the adjacency of orbits (`OrbitAdjacent`) has Euler
characteristic `1`. -/
def OrbitCliqueEulerCharacteristicStatement : Prop :=
  ∀ (P : Type u) [SemilatticeSup P] [Nonempty P] (σ : P ≃o P),
    (∀ x, σ x < x) → (∀ x y : P, ∃ k : ℕ, (σ ^ k) x ≤ y) →
    ∀ [Fintype (Quotient (orbitSetoid σ))],
      cliqueEulerCharacteristic (OrbitAdjacent σ) = 1

end Langlands.Combinatorics
