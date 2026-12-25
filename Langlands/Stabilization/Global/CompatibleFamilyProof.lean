import Langlands.Stabilization.Global.CompatibleFamily

/-! # Embedding a test as a member of a compatible family -/

noncomputable section
namespace Langlands.Stabilization.Global

theorem familyProjection : FamilyProjectionStatement := by
  classical
  intro F _ _ G _ W _ _ D L a A existsTransfer finiteImages
  have complete : ∀ f : D.space, ∃ X : A.Fam, A.Matches f X.val := by
    intro f
    have lift : ∀ e, ∃ g, A.imageAt e g = A.transfer e f :=
      fun e => existsTransfer e ⟨f, rfl⟩
    choose g hg using lift
    let t : ∀ e, A.Test e := fun e => if A.transfer e f = 0 then 0 else g e
    have ht : A.Matches f t := by
      intro e
      by_cases h : A.transfer e f = 0 <;> simp [t, h, hg]
    have st : Set.Finite {e | t e ≠ 0} := by
      refine (finiteImages f).subset ?_
      intro e he h
      exact he (by simp [t, show A.transfer e f = 0 from h])
    exact ⟨⟨t, st, f, ht⟩, ht⟩
  refine ⟨complete, fun e => ?_⟩
  have proj : Function.Surjective (A.member e) ↔ A.Lifts e := by
    constructor
    · rintro h _ ⟨g, rfl⟩
      obtain ⟨X, rfl⟩ := h g
      obtain ⟨f, hf⟩ := X.property.2
      exact ⟨f, hf e⟩
    · intro h g
      obtain ⟨f, hf⟩ := h (show A.imageAt e g ∈ LinearMap.range (A.imageAt e) from ⟨g, rfl⟩)
      obtain ⟨X, hx⟩ := complete f
      let t := Function.update X.val e g
      have ht : A.Matches f t := by
        intro i
        by_cases hi : i = e
        · subst i
          simpa [t] using hf
        · simpa [t, hi] using hx i
      have st : Set.Finite {i | t i ≠ 0} := by
        refine (X.property.1.insert e).subset ?_
        intro i hi
        by_cases h : i = e
        · exact Or.inl h
        · exact Or.inr (show X.val i ≠ 0 by simpa [t, h] using hi)
      exact ⟨⟨t, st, f, ht⟩, Function.update_self _ _ _⟩
  refine ⟨proj, fun {C} B b c mem => ?_⟩
  rw [← proj]
  constructor
  · intro h g
    obtain ⟨X, hx⟩ := h (c.symm g)
    exact ⟨b X, by rw [← mem, hx, c.apply_symm_apply]⟩
  · intro h g
    obtain ⟨X, hx⟩ := h (c g)
    exact ⟨b.symm X, c.injective (by rw [mem, b.apply_symm_apply, hx])⟩

end Langlands.Stabilization.Global
