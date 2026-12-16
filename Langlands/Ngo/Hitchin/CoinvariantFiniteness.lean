import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Finiteness of the monodromy coinvariants

The lattice criterion in Ngô §§4.10.5 and 5.4.7 and its comparison
with vanishing of fixed vectors after extending scalars.
-/

noncomputable section

open Representation
open scoped TensorProduct

universe u v w

namespace Langlands.Ngo.Hitchin

/-- The action on the cocharacter lattice underlying a representation. -/
@[instance_reducible]
def latticeAction {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    (ρ : Representation ℤ G M) : MulAction G M where
  smul g m := ρ g m
  one_smul m := by change ρ 1 m = m; rw [map_one]; rfl
  mul_smul g h m := by change ρ (g * h) m = ρ g (ρ h m); rw [map_mul]; rfl

/-- Action on the scalar extension of the cocharacter lattice. -/
@[instance_reducible]
def toralAction {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    (ρ : Representation ℤ G M) (k : Type w) [Field k] : MulAction G (k ⊗[ℤ] M) where
  smul g t := (ρ g).baseChange k t
  one_smul t := by
    change (ρ 1).baseChange k t = t
    rw [map_one, LinearMap.baseChange_one]
    rfl
  mul_smul g h t := by
    change (ρ (g * h)).baseChange k t = (ρ g).baseChange k ((ρ h).baseChange k t)
    rw [map_mul]
    change ((ρ g).comp (ρ h)).baseChange k t = _
    rw [LinearMap.baseChange_comp]
    rfl

/-- Integral vanishing detects finiteness without a condition on the
characteristic. Vanishing over a field suffices as well, and is equivalent
when the subgroup order is invertible in the field. -/
def CoinvariantFinitenessStatement : Prop :=
  ∀ (G : Type u) [Group G] (M : Type v) [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (ρ : Representation ℤ G M)
    (H : Subgroup G) [Finite H],
    letI := latticeAction ρ
    let Q := Coinvariants (ρ.comp H.subtype)
    (Finite Q ↔ ∀ m : M, (∀ h ∈ H, h • m = m) → m = 0) ∧
    ∀ (k : Type w) [Field k],
      letI := toralAction ρ k
      let Z := ∀ t : k ⊗[ℤ] M, (∀ h ∈ H, h • t = t) → t = 0
      (Z → Finite Q) ∧ ((Nat.card H : k) ≠ 0 → (Finite Q ↔ Z))

end Langlands.Ngo.Hitchin
