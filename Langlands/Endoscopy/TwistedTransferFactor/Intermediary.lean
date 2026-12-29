import Mathlib.Algebra.Group.End
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Subgroup

/-! # The intermediary subgroup for comparison of two torus embeddings -/

namespace Langlands.Endoscopy.TwistedTransferFactor

open Topology
universe u v y

namespace Intermediary

variable {W : Type u} [Group W] {E : Type v} [Group E] {T : Type y} [CommGroup T]
  (p : E →* W) (i : T →* E) (α : W →* MulAut T)

/-- Elements acting on the included torus by the prescribed Weil action. -/
def subgroup : Subgroup E where
  carrier := {x | ∀ t, x * i t = i (α (p x) t) * x}
  one_mem' := by intro t; simp
  mul_mem' := by
    intro x z hx hz t
    rw [mul_assoc, hz t, ← mul_assoc, hx _, map_mul p, map_mul α, MulAut.mul_apply, mul_assoc]
  inv_mem' := by
    intro x hx t
    have h : x * i (α (p x⁻¹) t) = i t * x := by
      rw [hx _, ← MulAut.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel,
        map_one p, map_one α, MulAut.one_apply]
    exact inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc, h, mul_inv_cancel_right])

/-- The projection restricted to the intermediary. -/
abbrev proj : subgroup p i α →* W := p.comp (subgroup p i α).subtype

/-- Every Weil element has a lift acting on the torus as prescribed. -/
def Realizable : Prop := ∀ w, ∃ x, p x = w ∧ ∀ t, x * i t = i (α w t) * x

end Intermediary

open Intermediary

/-- The subgroup is closed, projects by an open quotient map, and its fibers
are precisely the translates of the included torus. -/
def IntermediaryStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [T2Space W] [BaireSpace W]
    {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [SigmaCompactSpace E]
    {T : Type y} [CommGroup T] (p : E →* W) (i : T →* E) (α : W →* MulAut T),
    Continuous p → (∀ t, Continuous fun w => i (α w t)) →
    (∀ t, p (i t) = 1) → (∀ x, p x = 1 → (∀ t, x * i t = i t * x) → x ∈ i.range) →
    Realizable p i α →
      IsClosed (subgroup p i α : Set E) ∧ IsOpenMap (proj p i α) ∧ IsQuotientMap (proj p i α) ∧
      (∀ t, i t ∈ subgroup p i α) ∧
      ∀ x z : subgroup p i α, proj p i α x = proj p i α z ↔ ∃ t, x.val = i t * z.val

end Langlands.Endoscopy.TwistedTransferFactor
