import Langlands.Endoscopy.Classical.TitsLevi

/-! # The returning coroot sum lies in the split center -/

namespace Langlands.Endoscopy.ClassicalTits

variable {n : ℕ} {k : Kind} {L M N : Levi k n} {a b : Signed n} {r : Lattice n}

namespace Coroot

/-- The four shapes of a positive coroot, with the order of the two indices fixed. -/
theorem positive_iff : r ∈ positive k n ↔
    (∃ i j : Fin n, i < j ∧ axis i - axis j = r) ∨
    (k ≠ .linear ∧ ∃ i j : Fin n, i < j ∧ axis i + axis j = r) ∨
    (k = .odd ∧ ∃ i : Fin n, axis i + axis i = r) ∨
    (k = .symplectic ∧ ∃ i : Fin n, axis i = r) := by
  cases k <;> simp [positive]

/-- A strictly dominant test vector separates the two signs. -/
theorem height_pos (hr : r ∈ positive k n) :
    0 < dotProduct r (fun i => (n : ℤ) - i.val) := by
  rcases positive_iff.mp hr with ⟨i, j, hij, rfl⟩ | ⟨_, i, j, hij, rfl⟩ |
    ⟨_, i, rfl⟩ | ⟨_, i, rfl⟩ <;>
    simp only [axis, sub_dotProduct, add_dotProduct, single_dotProduct, one_mul] <;> omega

theorem neg_not_pos (hr : r ∈ positive k n) : -r ∉ positive k n := by
  intro h
  have h₁ := height_pos hr
  have h₂ := height_pos h
  rw [neg_dotProduct] at h₂
  omega

theorem act_comp (b a : Signed n) (x : Lattice n) :
    (b.comp a).act x = b.act (a.act x) := by
  ext i
  simp [Signed.act, Signed.comp]
  split <;> split <;> simp_all

theorem valid_comp (ha : a.valid k) (hb : b.valid k) : (b.comp a).valid k := by
  intro hk i
  simp [Signed.comp, ha hk, hb hk]

theorem act_injective (g : Signed n) : Function.Injective g.act := by
  intro x y h
  ext i
  cases hi : g.flip i <;> simpa [Signed.act, hi] using congrFun h (g.perm i)

theorem act_axis (g : Signed n) (i : Fin n) :
    g.act (axis i) = if g.flip i then -axis (g.perm i) else axis (g.perm i) := by
  ext j
  obtain ⟨j, rfl⟩ := g.perm.surjective j
  by_cases h : j = i
  · subst j; cases hf : g.flip i <;> simp [Signed.act, axis, hf]
  · cases g.flip i <;> simp [Signed.act, axis, h]

/-- A valid action preserves the absolute system, with either sign. -/
theorem act_sign (ha : a.valid k) (hr : r ∈ positive k n) :
    a.act r ∈ positive k n ∨ -a.act r ∈ positive k n := by
  have diff {i j : Fin n} (h : i ≠ j) :
      axis i - axis j ∈ positive k n ∨ -(axis i - axis j) ∈ positive k n := by
    rcases lt_or_gt_of_ne h with h | h
    · exact .inl (positive_iff.mpr (.inl ⟨i, j, h, rfl⟩))
    · rw [neg_sub]
      exact .inr (positive_iff.mpr (.inl ⟨j, i, h, rfl⟩))
  have plus {i j : Fin n} (h : i ≠ j) (hk : k ≠ .linear) :
      axis i + axis j ∈ positive k n := by
    refine positive_iff.mpr (.inr (.inl ⟨hk, ?_⟩))
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨i, j, h, rfl⟩
    · exact ⟨j, i, h, add_comm _ _⟩
  rcases positive_iff.mp hr with ⟨i, j, hij, rfl⟩ | ⟨hk, i, j, hij, rfl⟩ |
    ⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩
  · have h := a.perm.injective.ne hij.ne
    rw [map_sub, act_axis, act_axis]
    cases hi : a.flip i <;> cases hj : a.flip j
    · exact diff h
    · left
      simpa using plus h (fun e => Bool.noConfusion ((ha e j).symm.trans hj))
    · right
      simpa [sub_eq_add_neg, neg_add_rev, add_comm] using
        plus h (fun e => Bool.noConfusion ((ha e i).symm.trans hi))
    · simpa [sub_eq_add_neg, add_comm] using diff h.symm
  · have h := a.perm.injective.ne hij.ne
    rw [map_add, act_axis, act_axis]
    cases hi : a.flip i <;> cases hj : a.flip j
    · exact .inl (plus h hk)
    · simpa [sub_eq_add_neg] using diff h
    · simpa [sub_eq_add_neg, add_comm] using diff h.symm
    · right; simpa [neg_add_rev, add_comm] using plus h hk
  · rw [map_add, act_axis]
    have h : axis (a.perm i) + axis (a.perm i) ∈ positive .odd n :=
      positive_iff.mpr (.inr (.inr (.inl ⟨rfl, _, rfl⟩)))
    cases a.flip i
    · exact .inl h
    · right; simpa [neg_add_rev] using h
  · rw [act_axis]
    have h : axis (a.perm i) ∈ positive .symplectic n :=
      positive_iff.mpr (.inr (.inr (.inr ⟨rfl, _, rfl⟩)))
    cases a.flip i
    · exact .inl h
    · right; simpa using h

/-- The displacement of each integral vector under a coroot reflection is
an integral multiple of the coroot. The coefficient satisfies the usual
reflection formula with denominators cleared. -/
theorem reflection (hr : r ∈ positive k n) :
    ∃ g : Signed n, g.valid k ∧ ∀ x : Lattice n, ∃ c : ℤ,
      x - g.act x = c • r ∧ c * dotProduct r r = 2 * dotProduct r x := by
  rcases positive_iff.mp hr with ⟨i, j, hij, rfl⟩ | ⟨hk, i, j, hij, rfl⟩ |
    ⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩
  · refine ⟨⟨Equiv.swap i j, fun _ => false⟩, fun _ _ => rfl, fun x => ⟨x i - x j, ?_, ?_⟩⟩
    · ext t
      by_cases hi : t = i
      · subst t; simp [Signed.act, axis, hij.ne]
      by_cases hj : t = j
      · subst t; simp [Signed.act, axis, hij.ne']
      simp [Signed.act, axis, Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
    · simp [sub_dotProduct, axis, hij.ne, hij.ne', mul_comm]
  · refine ⟨⟨Equiv.swap i j, fun t => decide (t = i ∨ t = j)⟩,
      fun e => (hk e).elim, fun x => ⟨x i + x j, ?_, ?_⟩⟩
    · ext t
      by_cases hi : t = i
      · subst t; simp [Signed.act, axis, hij.ne]
      by_cases hj : t = j
      · subst t; simp [Signed.act, axis, hij.ne', add_comm]
      simp [Signed.act, axis, Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
    · simp [add_dotProduct, axis, hij.ne, hij.ne', mul_comm]
  · refine ⟨⟨Equiv.refl _, fun t => decide (t = i)⟩, (fun e => nomatch e),
      fun x => ⟨x i, ?_, ?_⟩⟩
    · ext t
      by_cases hi : t = i
      · subst t; simp [Signed.act, axis, mul_two]
      simp [Signed.act, axis, hi]
    · simp [add_dotProduct, axis]; omega
  · refine ⟨⟨Equiv.refl _, fun t => decide (t = i)⟩, (fun e => nomatch e),
      fun x => ⟨2 * x i, ?_, ?_⟩⟩
    · ext t
      by_cases hi : t = i
      · subst t; simp [Signed.act, axis, two_mul]
      simp [Signed.act, axis, hi]
    · simp [axis]

end Coroot

open Coroot

theorem Levi.Relative.comp (ha : L.Relative M a) (hb : M.Relative N b) :
    L.Relative N (b.comp a) := by
  refine ⟨valid_comp ha.1 hb.1, ?_, ?_⟩
  · intro x
    rw [act_comp, ha.2.1, hb.2.1, act_comp]
  · calc
      L.pos.image (b.comp a).act = (L.pos.image a.act).image b.act := by
        rw [Finset.image_image]
        exact Finset.image_congr fun x _ => act_comp b a x
      _ = N.pos := by rw [ha.2.2, hb.2.2]

theorem Levi.Relative.act_mem_pos_iff (ha : L.Relative M a) : a.act r ∈ M.pos ↔ r ∈ L.pos := by
  simp [← ha.2.2, (act_injective a).eq_iff]

/-- None of the three positive representatives in the sign test is a Levi coroot. -/
theorem Levi.Relative.returning_off_levi (ha : L.Relative M a) (hb : M.Relative N b)
    (hr : r ∈ returning k a b) :
    r ∉ L.pos ∧ -a.act r ∉ M.pos ∧ b.act (a.act r) ∉ N.pos := by
  obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp hr
  have h : a.act r ∉ M.pos := fun h' => neg_not_pos (Finset.mem_filter.mp h').1 h₁
  refine ⟨fun h' => h (ha.act_mem_pos_iff.mpr h'), ?_, fun h' => h (hb.act_mem_pos_iff.mp h')⟩
  intro h'
  have hm := hb.act_mem_pos_iff.mpr h'
  rw [map_neg] at hm
  exact neg_not_pos h₂ (Finset.mem_filter.mp hm).1

/-- Away from the Levi the sign is detected by the level, so changing by
an integral multiple of a Levi coroot cannot reverse the sign. -/
theorem Levi.Standard.positive_of_displacement (hL : L.Standard) {x y p : Lattice n} {c : ℤ}
    (hx : x ∈ positive k n) (hxL : x ∉ L.pos) (hp : p ∈ L.pos)
    (he : x - y = c • p) (hy : y ∈ positive k n ∨ -y ∈ positive k n) :
    y ∈ positive k n := by
  rcases hy with h | h
  · exact h
  have h₁ := hL.1 x hx
  have h₂ := hL.1 (-y) h
  rw [neg_dotProduct] at h₂
  have e := congrArg (fun v => dotProduct v L.level) he
  simp only [sub_dotProduct, smul_dotProduct, (Finset.mem_filter.mp hp).2, smul_zero] at e
  exact (hxL (Finset.mem_filter.mpr ⟨hx, by omega⟩)).elim

private theorem image_eq_of_closed (g : Signed n) {S : Finset (Lattice n)}
    (h : ∀ x ∈ S, g.act x ∈ S) : S.image g.act = S := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact h x hx
  · exact (Finset.card_image_of_injective S (act_injective g)).ge

/-- A valid action displacing vectors along a source Levi coroot preserves
all three sign tests through the path. -/
theorem Levi.Relative.image_returning_of_displacement
    (ha : L.Relative M a) (hb : M.Relative N b) (hL : L.Standard) (hM : M.Standard)
    (hN : N.Standard) {g : Signed n} (hg : g.valid k) {p : Lattice n} (hp : p ∈ L.pos)
    (hd : ∀ x, ∃ c : ℤ, x - g.act x = c • p) :
    (returning k a b).image g.act = returning k a b := by
  refine image_eq_of_closed g fun x hx => ?_
  obtain ⟨hxL, hxM, hxN⟩ := ha.returning_off_levi hb hx
  obtain ⟨h₀, h₁, h₂⟩ := Finset.mem_filter.mp hx
  obtain ⟨c, he⟩ := hd x
  have hpM := ha.act_mem_pos_iff.mpr hp
  have heM : a.act x - a.act (g.act x) = c • a.act p := by
    rw [← map_sub, he, map_zsmul]
  have h₀' := hL.positive_of_displacement h₀ hxL hp he (act_sign hg h₀)
  have h₁' : -a.act (g.act x) ∈ positive k n := by
    apply hM.positive_of_displacement (c := -c) h₁ hxM hpM
    · rw [neg_smul, ← heM, neg_sub, neg_sub_neg]
    · simpa only [neg_neg] using (act_sign ha.1 h₀').symm
  refine Finset.mem_filter.mpr ⟨h₀', h₁', ?_⟩
  apply hN.positive_of_displacement (c := c) h₂ hxN (hb.act_mem_pos_iff.mpr hpM)
  · rw [← map_sub, heM, map_zsmul]
  · simpa only [map_neg, neg_neg] using (act_sign hb.1 h₁').symm

/-- The Galois generators need only preserve the positive systems and
intertwine along the path. -/
theorem Levi.Relative.image_returning_galois
    (ha : L.Relative M a) (hb : M.Relative N b) (hL : L.Standard) (hM : M.Standard)
    (hN : N.Standard) : (returning k a b).image L.galois.act = returning k a b := by
  have pos {P : Levi k n} (hP : P.Standard) {x : Lattice n} (hx : x ∈ positive k n) :
      P.galois.act x ∈ positive k n :=
    hP.2.1 ▸ Finset.mem_image_of_mem P.galois.act hx
  refine image_eq_of_closed L.galois fun x hx => ?_
  obtain ⟨h₀, h₁, h₂⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨pos hL h₀, ?_, ?_⟩
  · rw [ha.2.1, ← map_neg]
    exact pos hM h₁
  · rw [ha.2.1, hb.2.1]
    exact pos hN h₂

theorem Coroot.fixed_sum {S : Finset (Lattice n)} {g : Signed n}
    (h : S.image g.act = S) : g.act (∑ x ∈ S, x) = ∑ x ∈ S, x := by
  rw [map_sum]
  calc
    _ = ∑ x ∈ S.image g.act, x := (Finset.sum_image (act_injective g).injOn).symm
    _ = _ := by rw [h]

/-- The sum is central integrally, before evaluation of the cocharacter. -/
theorem centralLattice : CentralLatticeStatement := by
  intro k n L M N hL hM hN a b ha hb
  refine ⟨ha.comp hb, fun _ hr => (ha.returning_off_levi hb hr).1,
    fixed_sum (ha.image_returning_galois hb hL hM hN), ?_⟩
  intro p hp
  obtain ⟨g, hg, hd⟩ := reflection (Finset.mem_filter.mp hp).1
  have hfix : g.act (defect k a b) = defect k a b := by
    apply fixed_sum
    exact ha.image_returning_of_displacement hb hL hM hN hg hp fun x =>
      let ⟨c, hc, _⟩ := hd x
      ⟨c, hc⟩
  obtain ⟨c, he, hc⟩ := hd (defect k a b)
  have h := congrArg (fun v => dotProduct v p) he
  simp only [hfix, sub_self, zero_dotProduct, smul_dotProduct, smul_eq_mul, hc] at h
  omega

end Langlands.Endoscopy.ClassicalTits
