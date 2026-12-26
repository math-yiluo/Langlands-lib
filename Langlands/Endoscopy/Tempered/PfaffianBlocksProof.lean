import Langlands.Endoscopy.Tempered.PfaffianBlocksStatement

/-! # Counting orders and orientations in the alternating sum -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Equiv Finset
namespace PfaffianBlocks

variable {J : Type*}

private def paired (p : Perm J × (J → Perm Bool)) : Perm (J × Bool) :=
  (prodCongrLeft fun _ : Bool => p.1) * prodCongrRight p.2

private theorem paired_apply (p : Perm J × (J → Perm Bool)) (j : J) (b : Bool) :
    paired p (j,b) = (p.1 j, p.2 j b) := rfl

private theorem paired_injective : Function.Injective (paired (J := J)) := by
  intro p q h
  have h' (j : J) (b : Bool) := DFunLike.congr_fun h (j,b)
  exact Prod.ext (Perm.ext fun j => congrArg Prod.fst (h' j false))
    (funext fun j => Perm.ext fun b => congrArg Prod.snd (h' j b))

variable [Fintype J]

private theorem paired_of_fst (σ : Perm (J × Bool))
    (h : ∀ j, (σ (j,false)).1 = (σ (j,true)).1) : σ ∈ Set.range paired := by
  let f := fun j => (σ (j,false)).1
  let l := fun (j : J) (b : Bool) => (σ (j,b)).2
  have he (j : J) (b : Bool) : f j = (σ (j,b)).1 := by
    cases b
    · rfl
    · exact h j
  have hf : Function.Surjective f := by
    intro k
    obtain ⟨⟨j,b⟩, hj⟩ := σ.surjective (k,false)
    exact ⟨j, (he j b).trans (congrArg Prod.fst hj)⟩
  have hl (j : J) : Function.Injective (l j) := by
    intro b c hbc
    exact congrArg Prod.snd (σ.injective (Prod.ext ((he j b).symm.trans (he j c)) hbc))
  refine ⟨⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf),
    fun j => Equiv.ofBijective (l j) (Finite.injective_iff_bijective.mp (hl j))⟩, ?_⟩
  apply Perm.ext
  rintro ⟨j,b⟩
  exact Prod.ext (he j b) rfl

private theorem sign_paired [DecidableEq J] (p : Perm J × (J → Perm Bool)) :
    Perm.sign (paired p) = ∏ j, Perm.sign (p.2 j) := by
  rw [paired, map_mul, Perm.sign_prodCongrLeft, Perm.sign_prodCongrRight,
    Fintype.prod_bool, Int.units_mul_self, one_mul]

private theorem orient {F : Type*} [Field F] (z : Bool → Bool → F) (a : F)
    (hu : z false true = a) (hl : z true false = -a) (σ : Perm Bool) :
    z (σ false) (σ true) = Perm.sign σ • a := by
  have h : σ true = !(σ false) := Bool.eq_not_of_ne (σ.injective.ne (by decide))
  cases he : σ false
  · have hid : σ = 1 := Perm.ext fun b => by cases b <;> simp [he,h]
    simpa [hid] using hu
  · have hsw : σ = swap false true := Perm.ext fun b => by cases b <;> simp [he,h]
    simpa [hsw, Perm.sign_swap (show false ≠ true by decide), Units.smul_def] using hl

end PfaffianBlocks

open PfaffianBlocks

theorem pfaffianBlocks : PfaffianBlocksStatement := by
  intro F _ ι _ _ J _ e A a ho hu hl
  classical
  let term (σ : Perm (J × Bool)) := Perm.sign σ •
    ∏ j, A (e (σ (j,false))) (e (σ (j,true)))
  have he : pfaffianSum e A = ∑ σ, term σ := by
    unfold pfaffianSum
    rw [← Equiv.sum_comp e.permCongr]
    simp only [Perm.sign_permCongr, Equiv.permCongr_apply, symm_apply_apply, term]
  rw [he]
  have hz (σ : Perm (J × Bool)) (hs : σ ∉ Set.range paired) : term σ = 0 := by
    obtain ⟨j,hj⟩ := not_forall.mp (mt (paired_of_fst σ) hs)
    unfold term
    rw [prod_eq_zero (mem_univ j) (ho _ _ hj _ _), smul_zero]
  have hc (p : Perm J × (J → Perm Bool)) : (∏ j, a j) = term (paired p) := by
    have hb (j : J) := orient (fun b c => A (e (p.1 j,b)) (e (p.1 j,c)))
      (a (p.1 j)) (hu _) (hl _) (p.2 j)
    unfold term
    simp only [paired_apply, hb, sign_paired, prod_smul, smul_smul, Int.units_mul_self,
      one_smul, Equiv.prod_comp]
  rw [← Fintype.sum_of_injective paired paired_injective (fun _ => ∏ j, a j) term hz hc]
  simp [Fintype.card_prod, Fintype.card_perm, nsmul_eq_mul]

end Langlands.Endoscopy.Tempered
