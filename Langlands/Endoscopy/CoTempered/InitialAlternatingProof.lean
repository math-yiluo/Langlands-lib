import Langlands.Endoscopy.CoTempered.InitialAlternating

/-! # A permutation of two summands -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open ECR Finsupp
open scoped Classical

universe w v a

section
variable {U : Type a} {a : Equiv.Perm U} {x y z : U}

private theorem one_of_two (h : (single x 1 + single y 1 : U →₀ ℕ) z ≠ 0) :
    z = x ∨ z = y := by
  by_contra! hn
  exact h (by rw [Finsupp.add_apply, single_eq_of_ne hn.1, single_eq_of_ne hn.2, add_zero])

private theorem two_swap
    (h : (single (a x) 1 + single (a y) 1 : U →₀ ℕ) = single x 1 + single y 1)
    (hm : a x ≠ x ∨ a y ≠ y) : a x = y ∧ a y = x := by
  have hx : a x = x ∨ a x = y := one_of_two (by rw [← h]; simp)
  have hy : a y = x ∨ a y = y := one_of_two (by rw [← h]; simp)
  rcases hm with hm | hm
  · have hxy := hx.resolve_left hm
    exact ⟨hxy,hy.resolve_right (fun he => hm (hxy.trans (a.injective (he.trans hxy.symm))))⟩
  · have hyx := hy.resolve_right hm
    exact ⟨hx.resolve_left (fun he => hm (hyx.trans (a.injective (he.trans hyx.symm)))),hyx⟩

end

/-- The one nonfixed code forces the transposition on the induction column. -/
theorem initialAlternating : InitialAlternatingStatement.{w,v,a} := by
  intro W U S j a b F I H comm fix move
  refine ⟨?_,?_,?_⟩
  · intro σ _ hpos he _ _
    obtain ⟨k,hk⟩ := he
    exact H.remove σ (by omega)
  · exact fun t ht hb σ hi => (H.isolated t ht hb σ hi).1
  intro t ht hb σ hi
  have hn : I (single (j t) 1) (j σ) ≠ 0 := Nat.ne_of_gt (single_le_iff.mp hi)
  obtain ⟨p,hp,hm⟩ := move t ht hb (fun he => hn (DFunLike.congr_fun he _))
  obtain ⟨⟨x,y,hxy,_,_,_⟩,hF⟩ := H.isolated t ht hb σ hi
  have hv := comm (single (j t) 1)
  rw [aubertAction_single,fix t ht,hxy,map_add,aubertAction_single,aubertAction_single] at hv
  rw [hxy] at hp hn
  obtain ⟨hx,hy⟩ := two_swap hv (by
    rcases one_of_two hp with rfl | rfl
    · exact .inl hm
    · exact .inr hm)
  rw [hF,hxy]
  rcases one_of_two hn with e | e
  · rw [e,hx]
  · rw [e,hy,add_comm]

end Langlands.Endoscopy.CoTempered
