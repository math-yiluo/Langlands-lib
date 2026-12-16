import Langlands.AlgebraicGeometry.SchemeCodimension

/-! # Codimension bounds under flat morphisms -/

open AlgebraicGeometry CategoryTheory

universe u

namespace Langlands.AlgebraicGeometry

/-- A monotone map between preorders that lifts every element above `f a` to an element
above `a` does not increase coheight. -/
theorem coheight_apply_le_of_lift {α β : Type*} [Preorder α] [Preorder β]
    (f : α → β) (hf : Monotone f)
    (hlift : ∀ ⦃a : α⦄ ⦃b : β⦄, f a ≤ b → ∃ a', a ≤ a' ∧ f a' = b) (a : α) :
    Order.coheight (f a) ≤ Order.coheight a := by
  have key : ∀ n : ℕ, ∀ a : α,
      (n : ℕ∞) ≤ Order.coheight (f a) → (n : ℕ∞) ≤ Order.coheight a := by
    intro n
    induction n with
    | zero => intro a _; simp
    | succ n ih =>
      intro a h
      have hn : ¬ Order.coheight (f a) ≤ n := by
        intro h'
        have := h.trans h'
        norm_cast at this
        omega
      rw [Order.coheight_le_coe_iff] at hn
      push Not at hn
      obtain ⟨b, hab, hb⟩ := hn
      obtain ⟨a', ha', rfl⟩ := hlift hab.le
      have hlt : a < a' :=
        lt_of_le_not_ge ha' fun h'' => lt_irrefl _ (hab.trans_le (hf h''))
      calc ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by push_cast; rfl
        _ ≤ Order.coheight a' + 1 := by gcongr; exact ih a' hb
        _ ≤ Order.coheight a := Order.coheight_add_one_le hlt
  exact ENat.forall_natCast_le_iff_le.mp fun n hn => key n a hn

/-- A flat morphism of schemes does not increase the coheight of a point. -/
theorem coheight_apply_le_of_flat {P X : Scheme.{u}} (p : P ⟶ X) [Flat p] (x : P) :
    Order.coheight (p x) ≤ Order.coheight x := by
  refine coheight_apply_le_of_lift p (fun a b h => ?_) (fun a b h => ?_) x
  · exact h.map p.continuous
  · obtain ⟨a', ha', hpa'⟩ := Flat.generalizingMap p h
    exact ⟨a', ha', hpa'⟩

/-- The pointwise and locus codimension bounds for flat morphisms. -/
theorem flatCodimension : FlatCodimensionStatement.{u} := by
  intro P X p _
  refine ⟨coheight_apply_le_of_flat p, fun S T hT => ?_⟩
  exact le_iInf₂ fun y hy =>
    (iInf₂_le (p y) (hT hy)).trans (coheight_apply_le_of_flat p y)

end Langlands.AlgebraicGeometry
