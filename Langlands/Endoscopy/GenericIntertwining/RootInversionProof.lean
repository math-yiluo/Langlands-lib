import Langlands.Endoscopy.GenericIntertwining.RootInversionStatement

/-! # Proof of the product identity over root inversion sets

This module proves `RootInversionProductStatement`, the product identity of
AGIKMS v3 Lemma A.6.2 (arXiv:2410.13504v3, p. 152). The product of `f (-β)` is
reindexed by `β ↦ -β`, every product over `R₁ = P₁ ∪ -P₁` is written with
`if` factors, and the eight sign cases of `β ∈ P₁`, `w₁ β ∈ P₂`,
`w₂ (w₁ β) ∈ P₃` are compared factor by factor.
-/

namespace Langlands.Endoscopy.GenericIntertwining

open scoped Pointwise

universe u v

/-- The product identity over root inversion sets (AGIKMS v3 Lemma A.6.2), for
every additive group `V` with decidable equality and every commutative group `M`. -/
theorem rootInversionProduct (V : Type u) [AddCommGroup V] [DecidableEq V]
    (M : Type v) [CommGroup M] : RootInversionProductStatement V M := by
  intro P₁ P₂ P₃ h₁ h₂ h₃ w₁ w₂ hw₁ hw₂ f
  have key : ∀ {P : Finset V}, Disjoint P (-P) → ∀ x ∈ P ∪ -P, (-x ∈ P ↔ x ∉ P) := by
    intro P hP x hx
    constructor
    · intro hnx hx'
      exact Finset.disjoint_left.mp hP hx' (Finset.mem_neg'.mpr hnx)
    · intro hx'
      rcases Finset.mem_union.mp hx with h | h
      · exact absurd h hx'
      · exact Finset.mem_neg'.mp h
  have negR : ∀ x ∈ P₁ ∪ -P₁, -x ∈ P₁ ∪ -P₁ := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_neg'.mpr (by simpa using h)))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_neg'.mp h))
  have ka : ∀ x ∈ P₁ ∪ -P₁, (-x ∈ P₁ ↔ x ∉ P₁) := key h₁
  have kb : ∀ x ∈ P₁ ∪ -P₁, (-w₁ x ∈ P₂ ↔ w₁ x ∉ P₂) :=
    fun x hx => key h₂ _ (hw₁ x hx)
  have kc : ∀ x ∈ P₁ ∪ -P₁, (-w₂ (w₁ x) ∈ P₃ ↔ w₂ (w₁ x) ∉ P₃) :=
    fun x hx => key h₃ _ (hw₂ _ (hw₁ x hx))
  rw [Finset.prod_mul_distrib]
  have hneg :
      ∏ x ∈ (P₁ ∪ -P₁).filter (fun β => β ∈ P₁ ∧ -w₁ β ∈ P₂ ∧ w₂ (w₁ β) ∈ P₃), f (-x) =
        ∏ x ∈ (P₁ ∪ -P₁).filter (fun β => -β ∈ P₁ ∧ w₁ β ∈ P₂ ∧ -w₂ (w₁ β) ∈ P₃), f x := by
    apply Finset.prod_nbij' (fun x => -x) (fun x => -x)
    · intro x hx
      simp only [Finset.mem_filter, map_neg, neg_neg] at hx ⊢
      exact ⟨negR x hx.1, hx.2⟩
    · intro x hx
      simp only [Finset.mem_filter, map_neg, neg_neg] at hx ⊢
      exact ⟨negR x hx.1, hx.2⟩
    · intro x _
      simp
    · intro x _
      simp
    · intro x _
      rfl
  rw [hneg]
  simp only [Finset.prod_filter]
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x hx
  simp only [ka x hx, kb x hx, kc x hx]
  by_cases ha : x ∈ P₁ <;> by_cases hb : w₁ x ∈ P₂ <;> by_cases hc : w₂ (w₁ x) ∈ P₃ <;>
    simp [ha, hb, hc]

end Langlands.Endoscopy.GenericIntertwining
