import Langlands.Covering.KazhdanPatterson.WeylMatrices
import Langlands.Group.GL.UpperBruhatFiltration
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite

/-! # Signed type A Weyl representatives and reduced words -/

namespace Langlands.KazhdanPatterson

open Matrix.SpecialLinearGroup (toGL toGL_injective)
open GeneralLinear (monomialRepresentative permutationInversions permutationInversionCount
  mem_permutationInversions_iff permutationInversionCount_eq_card_permutationInversions
  permutationInversionCount_one)

universe u

variable {r : ℕ} {F : Type u} [Field F]

private theorem simpleSwap_mul_left_cancel (i : Fin r) (w : Equiv.Perm (Fin (r + 1))) :
    simpleSwap i * (simpleSwap i * w) = w := by
  rw [← mul_assoc, simpleSwap, Equiv.swap_mul_self, one_mul]

private theorem simpleSwap_order {i : Fin r} {a b : Fin (r + 1)} (h : a < b)
    (hne : (a, b) ≠ (i.castSucc, i.succ)) : simpleSwap i a < simpleSwap i b := by
  have hi := Fin.castSucc_lt_succ (i := i)
  have hstep : (i.succ : ℕ) = (i.castSucc : ℕ) + 1 := rfl
  rcases eq_or_ne a i.castSucc with rfl | hxa
  · have hyb : b ≠ i.succ := fun e => hne (congrArg (Prod.mk i.castSucc) e)
    rw [simpleSwap, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h.ne.symm hyb]
    omega
  rcases eq_or_ne a i.succ with rfl | hxb
  · rw [simpleSwap, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (hi.trans h).ne.symm h.ne.symm]
    exact hi.trans h
  rcases eq_or_ne b i.castSucc with rfl | hya
  · rw [simpleSwap, Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_left]
    exact h.trans hi
  rcases eq_or_ne b i.succ with rfl | hyb
  · rw [simpleSwap, Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_right]
    omega
  rw [simpleSwap, Equiv.swap_apply_of_ne_of_ne hxa hxb,
    Equiv.swap_apply_of_ne_of_ne hya hyb]
  exact h

private theorem permutationInversions_simpleSwap_mul_of_lt
    (i : Fin r) (w : Equiv.Perm (Fin (r + 1)))
    (h : w.symm i.castSucc < w.symm i.succ) :
    permutationInversions (r + 1) (simpleSwap i * w) =
      insert (w.symm i.castSucc, w.symm i.succ) (permutationInversions (r + 1) w) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_insert, mem_permutationInversions_iff, Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨hab, hs⟩
    by_cases hpos : (a, b) = (w.symm i.castSucc, w.symm i.succ)
    · exact Or.inl hpos
    · right
      refine ⟨hab, ?_⟩
      rcases lt_trichotomy (w a) (w b) with hlt | heq | hgt
      · have hn : (w a, w b) ≠ (i.castSucc, i.succ) := fun he => hpos (Prod.ext
          (w.eq_symm_apply.mpr (congrArg Prod.fst he))
          (w.eq_symm_apply.mpr (congrArg Prod.snd he)))
        exact ((simpleSwap_order hlt hn).not_gt hs).elim
      · exact (hab.ne (w.injective heq)).elim
      · exact hgt
  · rintro (hpos | ⟨hab, hw⟩)
    · obtain ⟨ha, hb⟩ := Prod.mk.inj hpos
      subst a
      subst b
      exact ⟨h, by simp [simpleSwap]⟩
    · refine ⟨hab, simpleSwap_order hw ?_⟩
      intro he
      have hb : b = w.symm i.castSucc := w.eq_symm_apply.mpr (congrArg Prod.fst he)
      have ha : a = w.symm i.succ := w.eq_symm_apply.mpr (congrArg Prod.snd he)
      rw [ha, hb] at hab
      exact h.not_gt hab

private theorem permutationInversionCount_simpleSwap_mul_of_lt
    (i : Fin r) (w : Equiv.Perm (Fin (r + 1)))
    (h : w.symm i.castSucc < w.symm i.succ) :
    permutationInversionCount (r + 1) (simpleSwap i * w) =
      permutationInversionCount (r + 1) w + 1 := by
  rw [permutationInversionCount_eq_card_permutationInversions,
    permutationInversionCount_eq_card_permutationInversions,
    permutationInversions_simpleSwap_mul_of_lt i w h, Finset.card_insert_of_notMem]
  simp [mem_permutationInversions_iff, Fin.castSucc_lt_succ.le, h]

private theorem permutationInversionCount_simpleSwap_mul_of_gt
    (i : Fin r) (w : Equiv.Perm (Fin (r + 1)))
    (h : w.symm i.succ < w.symm i.castSucc) :
    permutationInversionCount (r + 1) (simpleSwap i * w) + 1 =
      permutationInversionCount (r + 1) w := by
  have h' : (simpleSwap i * w).symm i.castSucc < (simpleSwap i * w).symm i.succ := by
    change w.symm ((Equiv.swap i.castSucc i.succ).symm i.castSucc) <
      w.symm ((Equiv.swap i.castSucc i.succ).symm i.succ)
    simpa only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right] using h
  rw [← permutationInversionCount_simpleSwap_mul_of_lt i (simpleSwap i * w) h',
    simpleSwap_mul_left_cancel]

private theorem simpleWord_inversionCount_le (z : List (Fin r)) :
    permutationInversionCount (r + 1) (z.map simpleSwap).prod ≤ z.length := by
  induction z with
  | nil => simp [permutationInversionCount_one]
  | cons i z ih =>
    let w := (z.map simpleSwap).prod
    have hne := w.symm.injective.ne (Fin.castSucc_lt_succ (i := i)).ne
    change permutationInversionCount (r + 1) (simpleSwap i * w) ≤ z.length + 1
    change permutationInversionCount (r + 1) w ≤ z.length at ih
    rcases lt_or_gt_of_ne hne with h | h
    · rw [permutationInversionCount_simpleSwap_mul_of_lt i w h]
      omega
    · have hd := permutationInversionCount_simpleSwap_mul_of_gt i w h
      omega

private theorem exists_leftDescent (w : Equiv.Perm (Fin (r + 1))) (hw : w ≠ 1) :
    ∃ i : Fin r, w.symm i.succ < w.symm i.castSucc := by
  by_contra! h
  have hs : StrictMono w.symm := Fin.strictMono_iff_lt_succ.mpr fun i =>
    (h i).lt_of_ne (w.symm.injective.ne (Fin.castSucc_lt_succ (i := i)).ne)
  apply hw
  have hinv : w⁻¹ = 1 := Equiv.ext fun j => hs.apply_eq (x := j)
  simpa using congrArg Inv.inv hinv

private theorem exists_simpleWord_length_inversionCount (w : Equiv.Perm (Fin (r + 1))) :
    ∃ z : List (Fin r), (z.map simpleSwap).prod = w ∧
      z.length = permutationInversionCount (r + 1) w := by
  generalize hk : permutationInversionCount (r + 1) w = k
  induction k using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    by_cases hw : w = 1
    · subst w
      exact ⟨[], rfl, (permutationInversionCount_one _).symm.trans hk⟩
    · obtain ⟨i, hi⟩ := exists_leftDescent w hw
      have hd := permutationInversionCount_simpleSwap_mul_of_gt i w hi
      obtain ⟨z, hz, hlen⟩ := ih _ (by omega) (simpleSwap i * w) rfl
      refine ⟨i :: z, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons, hz, simpleSwap_mul_left_cancel]
      · change z.length + 1 = _
        omega

/-- The length of a minimal adjacent-transposition expression is the inversion count. -/
theorem weylReducedWord_length_eq_inversionCount (w : Equiv.Perm (Fin (r + 1))) :
    (weylReducedWord w).length = permutationInversionCount (r + 1) w := by
  have hlo := simpleWord_inversionCount_le (weylReducedWord w)
  rw [weylReducedWord_prod] at hlo
  obtain ⟨z, hz, hlen⟩ := exists_simpleWord_length_inversionCount w
  exact le_antisymm ((weylReducedWord_length_le hz).trans_eq hlen) hlo

/-- The unit in a column of the signed Weyl representative. Its exponent counts the
inversions ending in that column. -/
def weylColumnSign (w : Equiv.Perm (Fin (r + 1))) (j : Fin (r + 1)) : Fˣ :=
  (-1 : Fˣ) ^ ((permutationInversions (r + 1) w).filter fun p => p.2 = j).card

private theorem weylColumnSign_simpleSwap_mul_of_lt
    (i : Fin r) (w : Equiv.Perm (Fin (r + 1))) (j : Fin (r + 1))
    (h : w.symm i.castSucc < w.symm i.succ) :
    weylColumnSign (F := F) (simpleSwap i * w) j =
      (if w j = i.succ then -1 else 1) * weylColumnSign w j := by
  have hne : (w.symm i.castSucc, w.symm i.succ) ∉ permutationInversions (r + 1) w := by
    simp [mem_permutationInversions_iff, Fin.castSucc_lt_succ.le, h]
  simp only [weylColumnSign, permutationInversions_simpleSwap_mul_of_lt i w h,
    Finset.filter_insert]
  by_cases hj : w j = i.succ
  · have he : w.symm i.succ = j := w.symm_apply_eq.mpr hj.symm
    rw [ite_eq_left he, ite_eq_left hj, Finset.card_insert_of_notMem, pow_succ']
    exact fun hm => hne (Finset.mem_of_mem_filter _ hm)
  · have he : w.symm i.succ ≠ j := fun he => hj (w.symm_apply_eq.mp he).symm
    simp [he, hj]

private theorem toGL_simpleWeylWord_of_reduced (z : List (Fin r))
    (hz : z.length = permutationInversionCount (r + 1) (z.map simpleSwap).prod) :
    toGL ((z.map (simpleWeylMatrix (F := F))).prod) =
      monomialRepresentative (z.map simpleSwap).prod (weylColumnSign (F := F)
        (z.map simpleSwap).prod) := by
  induction z with
  | nil =>
    have hInv : permutationInversions (r + 1) 1 = ∅ := by
      rw [← Finset.card_eq_zero, ← permutationInversionCount_eq_card_permutationInversions,
        permutationInversionCount_one]
    have hSign : weylColumnSign (F := F) (1 : Equiv.Perm (Fin (r + 1))) = 1 := by
      funext j
      simp [weylColumnSign, hInv]
    simp [hSign, monomialRepresentative]
  | cons i z ih =>
    let w := (z.map simpleSwap).prod
    change z.length + 1 = permutationInversionCount (r + 1) (simpleSwap i * w) at hz
    have htail := simpleWord_inversionCount_le z
    change permutationInversionCount (r + 1) w ≤ z.length at htail
    have hne := w.symm.injective.ne (Fin.castSucc_lt_succ (i := i)).ne
    have ha : w.symm i.castSucc < w.symm i.succ := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · have hd := permutationInversionCount_simpleSwap_mul_of_gt i w h
        omega
    have hlen := permutationInversionCount_simpleSwap_mul_of_lt i w ha
    have hz' : z.length = permutationInversionCount (r + 1) w := by omega
    specialize ih hz'
    simp only [List.map_cons, List.prod_cons, map_mul, ih, toGL_simpleWeylMatrix,
      mul_monomialRepresentative]
    congr 1
    funext j
    exact (weylColumnSign_simpleSwap_mul_of_lt i w j ha).symm

/-- The canonical signed matrix has the given permutation and the inversion signs. -/
theorem toGL_weylMatrix_eq_monomialRepresentative (w : Equiv.Perm (Fin (r + 1))) :
    toGL (weylMatrix (F := F) w) = monomialRepresentative w (weylColumnSign w) := by
  simpa only [weylMatrix, weylReducedWord_prod] using
    toGL_simpleWeylWord_of_reduced (F := F) (weylReducedWord w)
      ((weylReducedWord_length_eq_inversionCount w).trans
        (congrArg (permutationInversionCount (r + 1)) (weylReducedWord_prod w).symm))

/-- Any minimal adjacent-transposition word gives the same special linear matrix. -/
theorem simpleWeylWord_eq_weylMatrix {w : Equiv.Perm (Fin (r + 1))} {z : List (Fin r)}
    (hprod : (z.map simpleSwap).prod = w) (hlen : z.length = (weylReducedWord w).length) :
    (z.map (simpleWeylMatrix (F := F))).prod = weylMatrix w := by
  apply toGL_injective
  have hz : z.length = permutationInversionCount (r + 1) (z.map simpleSwap).prod := by
    rw [hprod, hlen, weylReducedWord_length_eq_inversionCount]
  rw [toGL_simpleWeylWord_of_reduced z hz, hprod, toGL_weylMatrix_eq_monomialRepresentative]

end Langlands.KazhdanPatterson
