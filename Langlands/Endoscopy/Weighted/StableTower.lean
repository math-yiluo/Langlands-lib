import Mathlib.GroupTheory.Index
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Stable subtraction along induced elliptic parameters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

universe u v w z

/-- A family of groups with their Levi parameters, indexed by `α`. Each outgoing
index represents one proper induced elliptic parameter for the trivial Levi datum. -/
structure StableTower (α : Type u) where
  dim : α → ℕ
  proper : α → Type v
  [finite : ∀ i, Fintype (proper i)]
  child : ∀ i, proper i → α
  decrease : ∀ i s, dim (child i s) < dim i
  index : ∀ i, proper i → ℕ
  nonzero : ∀ i s, index i s ≠ 0

attribute [instance] StableTower.finite

namespace StableTower

variable {α : Type u}

/-- Construct the denominators using fixed dual centers in one common torus. -/
def ofCenters {T : Type*} [CommGroup T] (dim : α → ℕ)
    (proper : α → Type v) [∀ i, Fintype (proper i)] (child : ∀ i, proper i → α)
    (decrease : ∀ i s, dim (child i s) < dim i) (Z : α → Subgroup T)
    (_le : ∀ i s, Z i ≤ Z (child i s))
    (fin : ∀ i s, (Z i).IsFiniteRelIndex (Z (child i s))) : StableTower α where
  dim := dim
  proper := proper
  child := child
  decrease := decrease
  index i s := (Z i).relIndex (Z (child i s))
  nonzero i s := (fin i s).relIndex_ne_zero

variable (D : StableTower.{u,v} α)

/-- Stable value at `i` from the trivial-character weighted values on the tower. -/
def stable (J : α → ℂ) (i : α) : ℂ :=
  J i - ∑ s : D.proper i, (D.index i s : ℂ)⁻¹ * stable J (D.child i s)
termination_by D.dim i
decreasing_by exact D.decrease i s

theorem stable_eq (J : α → ℂ) (i : α) :
    D.stable J i = J i - ∑ s : D.proper i, (D.index i s : ℂ)⁻¹ * D.stable J (D.child i s) := by
  rw [stable]

/-- The full sum for the trivial Levi datum includes its identity lift with coefficient one. -/
theorem trivial_expansion (J : α → ℂ) (i : α) :
    J i = D.stable J i + ∑ s : D.proper i, (D.index i s : ℂ)⁻¹ * D.stable J (D.child i s) := by
  rw [D.stable_eq J i, sub_add_cancel]

/-- At a node without proper parameters there is no subtraction. -/
theorem stable_leaf (J : α → ℂ) (i : α) [IsEmpty (D.proper i)] : D.stable J i = J i := by
  rw [D.stable_eq]
  simp

/-- Compatibility of two recursions on possibly different index types. Each *pair*
can have its own correspondence of parameters. -/
def Matches {β : Type w} (C : StableTower.{w,z} β) (R : α → β → Prop) (a : α → β → ℂ) : Prop :=
  ∀ i j, R i j → ∃ e : D.proper i ≃ C.proper j, ∀ s,
    R (D.child i s) (C.child j (e s)) ∧ D.index i s = C.index j (e s) ∧
      a (D.child i s) (C.child j (e s)) = a i j

/-- Transport through every subtraction, allowing a common multiplier on each branch. -/
def TransportStatement : Prop :=
  ∀ {α : Type u} {β : Type w} (D : StableTower.{u,v} α) (C : StableTower.{w,z} β)
    (R : α → β → Prop) (a : α → β → ℂ) (J : α → ℂ) (K : β → ℂ),
    D.Matches C R a → (∀ i j, R i j → J i = a i j * K j) →
      ∀ i j, R i j → D.stable J i = a i j * C.stable K j

end StableTower
end Langlands.Endoscopy.Weighted
