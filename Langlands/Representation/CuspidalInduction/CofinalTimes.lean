import Langlands.Representation.CuspidalInduction.SignFlat

/-! Sample real times tending to infinity, with at most one marked
time strictly between each two successive samples. A step that skips
no mark can always advance by at least one. -/
noncomputable section
namespace CuspidalInduction.CutSpace
open Filter Set
variable {W : Set ℝ}

theorem next_time (fin : ∀ B, (W ∩ Icc 0 B).Finite) {a : ℝ} (ha : 0 ≤ a) (na : a ∉ W) :
    ∃ b : ℝ, a < b ∧ b ∉ W ∧ (W ∩ Icc a b).Subsingleton ∧
      (a + 1 ≤ b ∨ (W ∩ Ioo a b).Nonempty) := by
  let K := W ∩ Icc a (a+1)
  have fk : K.Finite := (fin (a+1)).subset fun _ h => ⟨h.1,ha.trans h.2.1,h.2.2⟩
  by_cases live : K.Nonempty
  · obtain ⟨m,hm,least⟩ := Set.exists_min_image K id fk live
    have am := lt_of_le_of_ne hm.2.1 (fun e => na (e.symm ▸ hm.1))
    let J := insert (a+2) ((W ∩ Icc 0 (a+2)) ∩ Ioi m)
    have fj : J.Finite := ((fin (a+2)).inter_of_left _).insert _
    obtain ⟨p,hp,minp⟩ := Set.exists_min_image J id fj ⟨_,mem_insert _ _⟩
    have mp : m < p := by
      rcases hp with e|hp
      · rw [e]; linarith [hm.2.2]
      exact hp.2
    obtain ⟨b,mb,bp⟩ := exists_between mp
    have ba := bp.trans_le (minp _ (mem_insert _ _))
    have uniq (t : ℝ) (ht : t ∈ W ∩ Icc a b) : t = m := by
      refine le_antisymm (le_of_not_gt fun lt => bp.not_ge (le_trans (minp _ ?_) ht.2.2)) ?_
      · exact Or.inr ⟨⟨ht.1,ha.trans ht.2.1,ht.2.2.trans ba.le⟩,lt⟩
      by_cases e : t ≤ a+1
      · exact least _ ⟨ht.1,ht.2.1,e⟩
      exact hm.2.2.trans (le_of_not_ge e)
    have ab := am.trans mb
    exact ⟨b,ab,fun hb => mb.ne (uniq b ⟨hb,ab.le,le_rfl⟩).symm,
      fun t ht u hu => (uniq t ht).trans (uniq u hu).symm,.inr ⟨m,hm.1,am,mb⟩⟩
  have empty : W ∩ Icc a (a+1) = ∅ := not_nonempty_iff_eq_empty.mp live
  have lt : a < a+1 := by linarith
  exact ⟨a+1,lt,fun e => live ⟨_,e,lt.le,le_rfl⟩,by rw [empty]; exact subsingleton_empty,.inl le_rfl⟩

theorem times (fin : ∀ B, (W ∩ Icc 0 B).Finite) (init : 0 ∉ W) :
    ∃ t : ℕ → ℝ, t 0 = 0 ∧ StrictMono t ∧ Tendsto t atTop atTop ∧
      (∀ i, t i ∉ W) ∧ (∀ i, (W ∩ Icc (t i) (t (i+1))).Subsingleton) := by
  let X := {a : ℝ // 0 ≤ a ∧ a ∉ W}
  have next (a : X) : ∃ b : X, a.val < b.val ∧ (W ∩ Icc a.val b.val).Subsingleton ∧
      (a.val + 1 ≤ b.val ∨ (W ∩ Ioo a.val b.val).Nonempty) := by
    obtain ⟨b,hb,h,s,p⟩ := next_time fin a.property.1 a.property.2
    exact ⟨⟨b,a.property.1.trans hb.le,h⟩,hb,s,p⟩
  choose step spec using next
  let r : ℕ → X := fun i => step^[i] ⟨0,le_rfl,init⟩
  let t := fun i => (r i).val
  have eq (i) : r (i+1) = step (r i) := Function.iterate_succ_apply' _ _ _
  have h (i) : t i < t (i+1) ∧ (W ∩ Icc (t i) (t (i+1))).Subsingleton ∧
      (t i + 1 ≤ t (i+1) ∨ (W ∩ Ioo (t i) (t (i+1))).Nonempty) := by
    unfold t
    rw [eq]
    exact spec _
  have mono := strictMono_nat_of_lt_succ (fun i => (h i).1)
  refine ⟨t,rfl,mono,?_,fun i => (r i).property.2,fun i => (h i).2.1⟩
  apply tendsto_atTop.2
  intro B
  suffices ex : ∃ n, B ≤ t n by
    obtain ⟨n,hn⟩ := ex
    exact (eventually_ge_atTop n).mono fun i hi => hn.trans (mono.monotone hi)
  by_contra! no
  have bounded : BddAbove (range t) := ⟨B,forall_mem_range.mpr fun i => (no i).le⟩
  obtain ⟨n,hn⟩ := exists_lt_of_lt_ciSup (show (⨆ i, t i) - 1 < ⨆ i, t i by linarith)
  have cross (i : ℕ) : (W ∩ Ioo (t (n+i)) (t (n+i+1))).Nonempty := by
    refine (h (n+i)).2.2.resolve_left ?_
    have u := le_ciSup bounded (n+i+1)
    have l := mono.monotone (Nat.le_add_right n i)
    linarith
  choose w hw using cross
  have inc : StrictMono w := strictMono_nat_of_lt_succ fun i =>
    (hw i).2.2.trans (by rw [Nat.add_assoc]; exact (hw (i+1)).2.1)
  have sub : range w ⊆ W ∩ Icc 0 B := by
    rintro _ ⟨i,rfl⟩
    exact ⟨(hw i).1,(r (n+i)).property.1.trans (hw i).2.1.le,(hw i).2.2.le.trans (no _).le⟩
  exact (infinite_range_of_injective inc.injective) ((fin B).subset sub)

end CuspidalInduction.CutSpace
