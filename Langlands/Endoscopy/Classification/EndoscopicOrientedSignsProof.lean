import Langlands.Endoscopy.Classification.EndoscopicOrientedSigns
import Langlands.Endoscopy.Classification.EndoscopicWeylSignsProof

/-! # Cancellation of the two exceptional type D boundary families -/

namespace Langlands.Endoscopy.Classification.EndoscopicWeyl.Oriented
open Finset

variable {d dp dn : Bool} {r rp rn : ℕ}

private theorem mem_parabolic {a : List ℕ × Bool} :
    a ∈ parabolics d r ↔ a.1 ∈ levis r ∧ (d = true → a.1.sum + 1 ≠ r) ∧
      (a.2 = true → d = true ∧ a.1.sum = r ∧ 1 < a.1.headD 0) := by
  simp [parabolics]

private theorem used_pos (b : Parabolic dp rp) (u : Option Bool) :
    ∀ k ∈ used b.val.1 u, 0 < k := by
  have hb := (mem_levis.mp (mem_parabolic.mp b.property).1).1
  unfold used
  split
  · exact fun k hk => hb k (List.mem_of_mem_tail hk)
  · exact hb

private theorem none_spec {b : Parabolic dp rp} (hu : none ∈ lifts dp rp b.val) :
    dp = true ∧ b.val.1.sum = rp ∧ b.val.1 = 1 :: b.val.1.tail := by
  unfold lifts at hu
  split at hu
  · rename_i h
    refine ⟨h.1, h.2.1, ?_⟩
    have he := h.2.2
    cases hx : b.val.1 <;> simp [hx] at he ⊢
    exact he
  · simp at hu

private theorem used_le {b : Parabolic dp rp} {u : Option Bool}
    (hu : u ∈ lifts dp rp b.val) : (used b.val.1 u).sum ≤ rp := by
  cases u with
  | some _ => exact (mem_levis.mp (mem_parabolic.mp b.property).1).2
  | none =>
    obtain ⟨_, h, ht⟩ := none_spec hu
    rw [ht, List.sum_cons] at h
    change b.val.1.tail.sum ≤ rp
    omega

private theorem sum_lifts (b : List ℕ × Bool) (dp : Bool) (rp : ℕ) :
    ∑ u ∈ lifts dp rp b, (-1 : ℂ) ^ (used b.1 u).length =
      (-1 : ℂ) ^ b.1.length := by
  unfold lifts
  split
  · rename_i h
    have he := h.2.2
    have hu : (univ : Finset (Option Bool)) = {none, some false, some true} := by decide
    rw [hu]
    cases hb : b.1 with
    | nil => simp [hb] at he
    | cons x l => simp [used, pow_succ]
  · simp [used]

abbrev Label := Σ _ : Option Bool × Option Bool, List (ℕ × ℕ)

/-- Labels over a fixed ordered target before imposing the ambient
orientation and residual rank conventions. -/
def raw (b : Parabolic dp rp) (c : Parabolic dn rn) : Finset Label :=
  (lifts dp rp b.val ×ˢ lifts dn rn c.val).sigma fun t =>
    merges (used b.val.1 t.1) (used c.val.1 t.2)

def ambient (d : Bool) (r : ℕ) (z : Label) : List ℕ × Bool :=
  (blocks z.2, orientation d r (blocks z.2) z.1.1 z.1.2)

private theorem mem_raw {b : Parabolic dp rp} {c : Parabolic dn rn} {z : Label} :
    z ∈ raw b c ↔ z.1.1 ∈ lifts dp rp b.val ∧ z.1.2 ∈ lifts dn rn c.val ∧
      (∀ k ∈ blocks z.2, 0 < k) ∧
      target z.2 = (used b.val.1 z.1.1, used c.val.1 z.1.2) := by
  rw [raw, mem_sigma, mem_product, and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine ⟨merges_spec (used_pos b _) (used_pos c _), ?_⟩
  rintro ⟨hp, ht⟩
  have hm := mem_merges_target hp
  rw [ht] at hm
  exact hm

private theorem sum_raw (b : Parabolic dp rp) (c : Parabolic dn rn) :
    ∑ z ∈ raw b c, (-1 : ℂ) ^ z.2.length =
      (-1 : ℂ) ^ (b.val.1.length + c.val.1.length) := by
  rw [raw, sum_sigma, sum_product, pow_add, ← sum_lifts b.val dp rp,
      ← sum_lifts c.val dn rn, sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  exact (sum_merges (used_pos b u) (used_pos c v)).trans (pow_add _ _ _)

private theorem raw_sum {b : Parabolic dp rp} {c : Parabolic dn rn} {z : Label}
    (hz : z ∈ raw b c) : (blocks z.2).sum =
      (used b.val.1 z.1.1).sum + (used c.val.1 z.1.2).sum := by
  rw [blocks_sum, ← sum_nonzero, ← sum_nonzero (z.2.map Prod.snd)]
  change (target z.2).1.sum + (target z.2).2.sum = _
  rw [(mem_raw.mp hz).2.2.2]

private theorem raw_le {b : Parabolic dp rp} {c : Parabolic dn rn} {z : Label}
    (hz : z ∈ raw b c) : (blocks z.2).sum ≤ rp + rn := by
  rw [raw_sum hz]
  exact Nat.add_le_add (used_le (mem_raw.mp hz).1) (used_le (mem_raw.mp hz).2.1)

private theorem full_lift {b : Parabolic true rp} {u : Option Bool}
    (hu : u ∈ lifts true rp b.val) (h : (used b.val.1 u).sum = rp) :
    ∃ x, u = some x ∧ b.val.1.sum = rp := by
  cases u with
  | some x => exact ⟨x, rfl, h⟩
  | none =>
    obtain ⟨_, he, ht⟩ := none_spec hu
    rw [ht, List.sum_cons] at he
    change b.val.1.tail.sum = rp at h
    omega

private theorem short_lift {b : Parabolic true rp} {u : Option Bool}
    (h : (used b.val.1 u).sum + 1 = rp) : u = none := by
  cases u with
  | some _ => exact False.elim ((mem_parabolic.mp b.property).2.1 rfl h)
  | none => rfl

private theorem all_lifts {b : Parabolic true rp} (hu : none ∈ lifts true rp b.val)
    (u : Option Bool) : u ∈ lifts true rp b.val := by
  unfold lifts at hu ⊢
  split at hu
  · rename_i h
    rw [ite_eq_left h]
    exact mem_univ _
  · simp at hu

private theorem lift_empty {b : Parabolic true rp} {x : Bool}
    (hu : some x ∈ lifts true rp b.val) (he : b.val.1 = []) : x = false := by
  have h : b.val.2 = false := by
    by_contra h
    have ht := (mem_parabolic.mp b.property).2.2 (by simpa using h)
    simp [he] at ht
  simpa [lifts, he, h] using hu

private theorem target_left (L : List (ℕ × ℕ)) :
    target ((1, 0) :: L) = (1 :: (target L).1, (target L).2) := by
  simp [target]

private theorem target_right (L : List (ℕ × ℕ)) :
    target ((0, 1) :: L) = ((target L).1, 1 :: (target L).2) := by
  simp [target]

private def oddFull (r : ℕ) (z : Label) : Prop :=
  (blocks z.2).sum = r ∧ (z.1.1.getD false ^^ z.1.2.getD false) = true ∧
    (blocks z.2).headD 0 ≤ 1

private def restore (z : Label) : Label :=
  if z.1.1 = none then ⟨(some (!z.1.2.getD false), z.1.2), (1, 0) :: z.2⟩
  else ⟨(z.1.1, some (!z.1.1.getD false)), (0, 1) :: z.2⟩

private def erase (z : Label) : Label :=
  if z.2.headD (0, 0) = (1, 0) then ⟨(none, z.1.2), z.2.tail⟩
  else ⟨(z.1.1, none), z.2.tail⟩

private theorem restore_spec {b : Parabolic true rp} {c : Parabolic true rn} {z : Label}
    (hz : z ∈ raw b c) (hs : (blocks z.2).sum + 1 = rp + rn) :
    restore z ∈ raw b c ∧ oddFull (rp + rn) (restore z) ∧ erase (restore z) = z := by
  obtain ⟨⟨u,v⟩, L⟩ := z
  have hsum := raw_sum hz
  obtain ⟨hu, hv, hp, ht⟩ := mem_raw.mp hz
  dsimp only at hu hv hp ht hs hsum
  have h₁ := used_le hu
  have h₂ := used_le hv
  by_cases he : (used b.val.1 u).sum = rp
  · obtain ⟨x, rfl, _⟩ := full_lift hu he
    have hnone : v = none := short_lift (b := c) (by omega)
    subst v
    obtain ⟨_, _, hc⟩ := none_spec hv
    change target L = (b.val.1, c.val.1.tail) at ht
    refine ⟨mem_raw.mpr ⟨hu, all_lifts hv _, ?_, ?_⟩, ?_, rfl⟩
    · exact List.forall_mem_cons.mpr ⟨by decide, hp⟩
    · change target ((0, 1) :: L) = (b.val.1, c.val.1)
      rw [target_right, ht]
      exact congrArg (Prod.mk b.val.1) hc.symm
    · refine ⟨?_, by cases x <;> rfl, by exact le_rfl⟩
      change 1 + (blocks L).sum = rp + rn
      omega
  · have hnone : u = none := short_lift (b := b) (by omega)
    subst u
    obtain ⟨y, rfl, _⟩ := full_lift hv (by omega)
    obtain ⟨_, _, hb⟩ := none_spec hu
    change target L = (b.val.1.tail, c.val.1) at ht
    refine ⟨mem_raw.mpr ⟨all_lifts hu _, hv, ?_, ?_⟩, ?_, rfl⟩
    · exact List.forall_mem_cons.mpr ⟨by decide, hp⟩
    · change target ((1, 0) :: L) = (b.val.1, c.val.1)
      rw [target_left, ht]
      exact congrArg (fun a => (a, c.val.1)) hb.symm
    · refine ⟨?_, by cases y <;> rfl, by exact le_rfl⟩
      change 1 + (blocks L).sum = rp + rn
      omega

private theorem erase_spec {b : Parabolic true rp} {c : Parabolic true rn} {z : Label}
    (hz : z ∈ raw b c) (ho : oddFull (rp + rn) z) :
    erase z ∈ raw b c ∧ (blocks (erase z).2).sum + 1 = rp + rn ∧ restore (erase z) = z := by
  obtain ⟨⟨u,v⟩, L⟩ := z
  have hsum := raw_sum hz
  obtain ⟨hu, hv, hp, ht⟩ := mem_raw.mp hz
  obtain ⟨hs, hx, hd⟩ := ho
  dsimp only at hu hv hp ht hs hx hd hsum
  have h₁ := used_le hu
  have h₂ := used_le hv
  obtain ⟨x, rfl, hb⟩ := full_lift hu (by omega)
  obtain ⟨y, rfl, hc⟩ := full_lift hv (by omega)
  change (x ^^ y) = true at hx
  change target L = (b.val.1, c.val.1) at ht
  cases L with
  | nil =>
    have hx' := lift_empty hu (congrArg Prod.fst ht.symm)
    have hy' := lift_empty hv (congrArg Prod.snd ht.symm)
    simp [hx', hy'] at hx
  | cons p l =>
    obtain ⟨i, j⟩ := p
    change ∀ k ∈ (i + j) :: blocks l, 0 < k at hp
    obtain ⟨hpos, hl⟩ := List.forall_mem_cons.mp hp
    change i + j ≤ 1 at hd
    change i + j + (blocks l).sum = rp + rn at hs
    have hij : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [target_left] at ht
      obtain ⟨he, hf⟩ := Prod.mk.inj ht
      have hn : none ∈ lifts true rp b.val := by
        unfold lifts
        rw [ite_eq_left ⟨rfl, hb, by rw [← he]; rfl⟩]
        exact mem_univ _
      refine ⟨mem_raw.mpr ⟨hn, hv, hl, ?_⟩, ?_, ?_⟩
      · change target l = (b.val.1.tail, c.val.1)
        rw [← he, ← hf]
        rfl
      · change (blocks l).sum + 1 = rp + rn
        omega
      · cases x <;> cases y <;> first | rfl | contradiction
    · rw [target_right] at ht
      obtain ⟨he, hf⟩ := Prod.mk.inj ht
      have hn : none ∈ lifts true rn c.val := by
        unfold lifts
        rw [ite_eq_left ⟨rfl, hc, by rw [← hf]; rfl⟩]
        exact mem_univ _
      refine ⟨mem_raw.mpr ⟨hu, hn, hl, ?_⟩, ?_, ?_⟩
      · change target l = (b.val.1, c.val.1.tail)
        rw [← he, ← hf]
        rfl
      · change (blocks l).sum + 1 = rp + rn
        omega
      · cases x <;> cases y <;> first | rfl | contradiction

private theorem sign_restore (z : Label) :
    (-1 : ℂ) ^ z.2.length = -(-1 : ℂ) ^ (restore z).2.length := by
  unfold restore
  split <;> simp [pow_succ]

private theorem cancel (b : Parabolic true rp) (c : Parabolic true rn) :
    ∑ z ∈ raw b c with ambient true (rp + rn) z ∉ parabolics true (rp + rn),
      (-1 : ℂ) ^ z.2.length = 0 := by
  classical
  let s := (raw b c).filter (fun z => (blocks z.2).sum + 1 = rp + rn)
  let t := (raw b c).filter (oddFull (rp + rn))
  have hst : Disjoint s t := by
    refine disjoint_left.mpr fun z hs ht => ?_
    have h := (mem_filter.mp hs).2
    have k := (mem_filter.mp ht).2.1
    omega
  have hbad : (raw b c).filter (fun z => ambient true (rp + rn) z ∉ parabolics true (rp + rn)) =
      s ∪ t := by
    ext z
    by_cases hz : z ∈ raw b c
    · have ha := mem_levis.mpr ⟨(mem_raw.mp hz).2.2.1, raw_le hz⟩
      by_cases he : (blocks z.2).sum = rp + rn
      · simp [s, t, hz, mem_parabolic, ambient, orientation, ha, oddFull, he]
      · simp [s, t, hz, mem_parabolic, ambient, orientation, ha, oddFull, he]
    · simp [s, t, hz]
  rw [hbad, sum_union hst, add_eq_zero_iff_eq_neg, ← sum_neg_distrib]
  apply sum_bij (fun z _ => restore z)
  · intro z hz
    obtain ⟨h, h'⟩ := mem_filter.mp hz
    obtain ⟨h₁, h₂, _⟩ := restore_spec h h'
    exact mem_filter.mpr ⟨h₁, h₂⟩
  · intro z hz w hw he
    obtain ⟨h, h'⟩ := mem_filter.mp hz
    obtain ⟨k, k'⟩ := mem_filter.mp hw
    exact (restore_spec h h').2.2.symm.trans ((congrArg erase he).trans (restore_spec k k').2.2)
  · intro z hz
    obtain ⟨h, h'⟩ := mem_filter.mp hz
    obtain ⟨h₁, h₂, h₃⟩ := erase_spec h h'
    exact ⟨erase z, mem_filter.mpr ⟨h₁, h₂⟩, h₃⟩
  · exact fun z _ => sign_restore z

private theorem sum_valid (b : Parabolic dp rp) (c : Parabolic dn rn) (hr : rp + rn ≤ r)
    (hd : d = true → (rp + rn = r ∧ dp = true ∧ dn = true) ∨ rp + rn + 2 ≤ r) :
    ∑ z ∈ raw b c with ambient d r z ∈ parabolics d r, (-1 : ℂ) ^ z.2.length =
      (-1 : ℂ) ^ (b.val.1.length + c.val.1.length) := by
  rw [← sum_raw]
  have hzero : ∑ z ∈ raw b c with ambient d r z ∉ parabolics d r, (-1 : ℂ) ^ z.2.length = 0 := by
    by_cases he : d = true ∧ rp + rn = r ∧ dp = true ∧ dn = true
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact cancel b c
    apply sum_eq_zero
    intro z hz
    obtain ⟨hz, hn⟩ := mem_filter.mp hz
    have hsum := raw_le hz
    have ha := mem_levis.mpr ⟨(mem_raw.mp hz).2.2.1, hsum.trans hr⟩
    exfalso
    apply hn
    by_cases h : d = true
    · have hgap := (hd h).resolve_left (fun hh => he ⟨h, hh⟩)
      have hm : (blocks z.2).sum + 1 ≠ r := by omega
      have hl : (blocks z.2).sum ≠ r := by omega
      simp [mem_parabolic, ambient, orientation, ha, hm, hl]
    · simp [mem_parabolic, ambient, orientation, ha, h]
  exact (add_zero _).symm.trans (by
    rw [← hzero]
    exact sum_filter_add_sum_filter_not _ _ _)

private def label {a : Parabolic d r} (w : Entry a dp dn rp rn) : Label :=
  ⟨w.val.2.1, w.val.2.2.val⟩

private theorem recover {a : Parabolic d r} (w : Entry a dp dn rp rn) :
    ambient d r (label w) = a.val := by
  have he : blocks (label w).2 = a.val.1 := mem_splits.mp w.val.2.2.property
  rw [ambient, he]
  exact Prod.ext rfl w.property.2.2.2

private theorem label_mem {a : Parabolic d r} {w : Entry a dp dn rp rn}
    {j : Parabolic dp rp × Parabolic dn rn} (hw : w.val.1 = j) :
    label w ∈ (raw j.1 j.2).filter (fun z => ambient d r z ∈ parabolics d r) := by
  subst j
  have hp := (mem_levis.mp (mem_parabolic.mp a.property).1).1
  have he : blocks (label w).2 = a.val.1 := mem_splits.mp w.val.2.2.property
  rw [← he] at hp
  refine mem_filter.mpr ⟨mem_raw.mpr ⟨w.property.1, w.property.2.1, hp, w.property.2.2.1⟩, ?_⟩
  rw [recover]
  exact a.property

/-- The ambient index is uniquely determined by a valid label. -/
theorem signStatement : SignStatement := by
  intro d dp dn r rp rn hr hd j
  rw [row_sum]
  change _ = (-1 : ℂ) ^ (j.1.val.1.length + j.2.val.1.length)
  rw [← sum_valid j.1 j.2 hr hd]
  apply sum_bij (fun z _ => label z.2)
  · rintro ⟨a,w⟩ hw
    exact label_mem ((row_mem _ _ _).mp hw)
  · rintro ⟨a,w⟩ hw ⟨a',w'⟩ hw' he
    have ha : a = a' := Subtype.ext ((recover w).symm.trans
      ((congrArg (ambient d r) he).trans (recover w')))
    subst a'
    have ht : w.val.1 = w'.val.1 :=
      ((row_mem _ _ _).mp hw).trans ((row_mem _ _ _).mp hw').symm
    apply congrArg (Sigma.mk a)
    apply Subtype.ext
    exact Prod.ext ht (Prod.ext (congrArg Sigma.fst he)
      (Subtype.ext (congrArg (fun z : Label => z.2) he)))
  · intro z hz
    obtain ⟨hl, ha⟩ := mem_filter.mp hz
    obtain ⟨hu, hv, _, ht⟩ := mem_raw.mp hl
    let a : Parabolic d r := ⟨ambient d r z, ha⟩
    let w : Entry a dp dn rp rn :=
      ⟨(j, z.1, ⟨z.2, mem_splits.mpr rfl⟩), hu, hv, ht, rfl⟩
    exact ⟨⟨a,w⟩, (row_mem _ _ _).mpr rfl, rfl⟩
  · rintro ⟨a,w⟩ _
    have he : blocks (label w).2 = a.val.1 := mem_splits.mp w.val.2.2.property
    exact congrArg (fun n => (-1 : ℂ) ^ n)
      ((congrArg List.length he.symm).trans (List.length_map _))

end Langlands.Endoscopy.Classification.EndoscopicWeyl.Oriented
