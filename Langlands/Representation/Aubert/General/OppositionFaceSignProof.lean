import Langlands.Representation.Aubert.General.OppositionFaceSign

/-! # A common orientation for all refinements under opposition -/

open Finset Langlands.Group.RelativeWeylIndexing

namespace Langlands.Aubert.CutComplex

/-- Opposition on retained sets is induced by a single embedding on labels. -/
private theorem exists_opposition_embedding {B W : Type*} [Fintype B] [Group W] [Fintype W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    ∃ σ : B ↪ B, ∀ I : Finset B, associatedSubset cs I = I.map σ := by
  have hcard (I : Finset B) : (associatedSubset cs I).card = I.card :=
    card_associatedSubsetEquiv cs I
  have hone (a : B) : ∃ b : B, associatedSubset cs {a} = {b} :=
    card_eq_one.mp ((hcard {a}).trans (card_singleton a))
  choose f hf using hone
  have hinj : Function.Injective f := by
    intro a b hab
    apply Finset.singleton_injective
    apply (associatedSubset_involutive cs).injective
    rw [hf, hf, hab]
  refine ⟨⟨f, hinj⟩, fun I => Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
    apply associatedSubset_mono cs (singleton_subset_iff.mpr ha)
    rw [hf]
    exact mem_singleton_self _
  · rw [hcard, card_map]

/-- Orient the removed labels by the ambient opposition permutation. -/
theorem oppositionFaceSign : OppositionFaceSignStatement := by
  intro B _ _ W _ _ M cs
  obtain ⟨σ, hσ⟩ := exists_opposition_embedding cs
  have hface (I : Finset B) : face σ (univ \ I) = univ \ associatedSubset cs I := by
    simp [face, Finset.map_sdiff, univ_map_embedding, hσ]
  refine ⟨fun I => faceSign σ (univ \ I), fun I => faceSign_ne_zero σ _, ?_, ?_⟩
  · intro I hI
    have hc : (univ \ I).card = 1 := by rw [card_univ_sdiff, ← hI, Nat.add_sub_cancel_left]
    obtain ⟨a, ha⟩ := card_eq_one.mp hc
    simp [ha, faceSign, univ_map_embedding, sign, position]
  · intro K a ha κ _ _ e b h₀ h₁
    have hbase : face e ∅ = face σ (univ \ K) := h₀.trans (hface K).symm
    have hedge : face e (insert b ∅) = face σ (insert a (univ \ K)) := by
      rw [← sdiff_erase (mem_univ a), hface, LawfulSingleton.insert_empty_eq, h₁]
    rw [face_insert, face_insert, ← hbase] at hedge
    have hb : e b = σ a := (insert_inj (by simp)).mp hedge
    have hsingle : faceSign e {b} = sign (face e ∅) (e b) := by simp [faceSign, face]
    dsimp only
    rw [sdiff_erase (mem_univ a), faceSign_insert σ (univ \ K) a (by simp [ha]), sign_insert_self,
      hsingle, hbase, hb, mul_assoc, sign_square, mul_one]

end Langlands.Aubert.CutComplex
