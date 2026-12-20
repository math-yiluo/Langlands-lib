import Langlands.Endoscopy.Classical.TitsBlocks
import Langlands.Endoscopy.Classical.TitsCentralLatticeProof
import Langlands.Endoscopy.Classical.SplitBCLeviProof

/-! # Based signed permutations of symplectic and odd orthogonal flags -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.BC

open EvenOrthogonal (Cuts)
open SplitBC (Family last_le)
open SplitBC.LeviBlocks

variable {n : ℕ} {c d : Cuts n} {b : Family} {a : Signed n} {B : BlockMap c d}

namespace Intervals

/-- Membership of an axis in the block ending at `k`. -/
def Inside (c : Cuts n) (k : c.ends) (i : Fin n) : Prop :=
  c.start k ≤ i.val ∧ i.val < k.val

def first (c : Cuts n) (k : c.ends) : Fin n :=
  ⟨c.start k, (start_lt c k).trans_le (c.bounds k k.property).2⟩

theorem first_mem (c : Cuts n) (k : c.ends) : Inside c k (first c k) :=
  ⟨le_rfl, start_lt c k⟩

theorem Inside.lt_last {k : c.ends} {i : Fin n} (h : Inside c k i) : i.val < c.last :=
  h.2.trans_le (end_le_last c k.property)

theorem Inside.unique {k l : c.ends} {i : Fin n} (h : Inside c k i) (h' : Inside c l i) : k = l := by
  apply Subtype.ext
  rcases lt_trichotomy k.val l.val with hkl | hkl | hkl
  · exact (h.2.not_ge ((le_start c k.property hkl).trans h'.1)).elim
  · exact hkl
  · exact (h'.2.not_ge ((le_start c l.property hkl).trans h.1)).elim

theorem locate (c : Cuts n) (i : Fin n) (hi : i.val < c.last) : ∃ k, Inside c k i := by
  obtain ⟨k, u, hu⟩ := exists_blockPos c (x := SplitBC.row .sp i) hi
  have h : c.start k + u.val = i.val := congrArg Fin.val hu
  refine ⟨k, by omega, ?_⟩
  have ht : c.start k + u.val < k.val := blockPos_lt_end (b := .sp) c k u
  omega

theorem Inside.label {k : c.ends} {i : Fin n} (h : Inside c k i) (b : Family) :
    (level b c).level i = -key c k := by
  change -SplitBC.cutLabel b c (SplitBC.row b i) = _
  unfold SplitBC.cutLabel
  rw [ite_eq_left (show (SplitBC.row b i).val < c.last from h.lt_last)]
  change -(((c.ends.filter (· ≤ i.val)).card : ℤ) - c.ends.card) = _
  rw [filter_le_eq c h.1 h.2]
  rfl

theorem residual (b : Family) (c : Cuts n) (i : Fin n) (hi : c.last ≤ i.val) :
    (level b c).level i = 0 := by
  have hrev : ¬ (SplitBC.row b i).rev.val < c.last := by
    have := SplitBC.two_mul_le_size b n
    rw [Fin.val_rev]
    change ¬ SplitBC.size b n - (i.val + 1) < c.last
    omega
  change -SplitBC.cutLabel b c (SplitBC.row b i) = 0
  rw [SplitBC.cutLabel, ite_eq_right (show ¬ (SplitBC.row b i).val < c.last from hi.not_gt),
    ite_eq_right hrev, neg_zero]

theorem zero_iff (b : Family) (c : Cuts n) (i : Fin n) :
    (level b c).level i = 0 ↔ c.last ≤ i.val := by
  refine ⟨fun h => ?_, residual b c i⟩
  by_contra! hi
  obtain ⟨k, hk⟩ := locate c i hi
  rw [hk.label b] at h
  have := key_neg c k.property
  omega

theorem nonneg (b : Family) (c : Cuts n) (i : Fin n) : 0 ≤ (level b c).level i := by
  rcases lt_or_ge i.val c.last with hi | hi
  · obtain ⟨k, hk⟩ := locate c i hi
    rw [hk.label b]
    exact neg_nonneg.mpr (key_neg c k.property).le
  · exact (residual b c i hi).ge

theorem Inside.same_iff {k : c.ends} {i : Fin n} (h : Inside c k i) (b : Family) (x : Fin n) :
    Inside c k x ↔ (level b c).level x = (level b c).level i := by
  refine ⟨fun hx => (hx.label b).trans (h.label b).symm, fun hx => ?_⟩
  rw [h.label b] at hx
  rcases lt_or_ge x.val c.last with hx' | hx'
  · obtain ⟨l, hl⟩ := locate c x hx'
    rw [hl.label b] at hx
    have he : l = k := Subtype.ext (key_injective c l.property k.property (neg_injective hx))
    exact he ▸ hl
  · rw [residual b c x hx'] at hx
    have := key_neg c k.property
    omega

/-- Half-open intervals, allowing the upper bound to equal the rank. -/
def span (n l r : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => l ≤ i.val ∧ i.val < r

@[simp] theorem mem_span {l r : ℕ} {i : Fin n} : i ∈ span n l r ↔ l ≤ i.val ∧ i.val < r := by
  simp [span]

theorem card_span (l : ℕ) {r : ℕ} (h : r ≤ n) : (span n l r).card = r - l := by
  rw [← Nat.card_Ico]
  refine Finset.card_bij (fun i _ => i.val) (fun i hi => Finset.mem_Ico.mpr (mem_span.mp hi))
    (fun _ _ _ _ e => Fin.ext e) ?_
  intro i hi
  have hh := Finset.mem_Ico.mp hi
  exact ⟨⟨i, hh.2.trans_le h⟩, mem_span.mpr hh, rfl⟩

theorem length_eq (p : Equiv.Perm (Fin n)) {l r u v : ℕ} (hr : r ≤ n) (hv : v ≤ n)
    (h : ∀ i : Fin n, l ≤ i.val ∧ i.val < r ↔ u ≤ (p i).val ∧ (p i).val < v) :
    r - l = v - u := by
  rw [← card_span l hr, ← card_span u hv]
  refine Finset.card_bij (fun i _ => p i) ?_ (fun _ _ _ _ e => p.injective e) ?_
  · exact fun i hi => mem_span.mpr ((h i).mp (mem_span.mp hi))
  · intro j hj
    obtain ⟨i, rfl⟩ := p.surjective j
    exact ⟨i, mem_span.mpr ((h i).mpr (mem_span.mp hj)), rfl⟩

/-- The source prefix strictly before `i` becomes a prefix or a suffix. -/
theorem offset (p : Equiv.Perm (Fin n)) {l r u v : ℕ} (hv : v ≤ n)
    (h : ∀ x : Fin n, l ≤ x.val ∧ x.val < r ↔ u ≤ (p x).val ∧ (p x).val < v)
    (i : Fin n) (hi : l ≤ i.val ∧ i.val < r) (s : Bool)
    (ho : ∀ x : Fin n, l ≤ x.val ∧ x.val < r →
      (x < i ↔ if s then p i < p x else p x < p i)) :
    (p i).val = if s then v - 1 - (i.val - l) else u + (i.val - l) := by
  have hpi := (h i).mp hi
  cases s
  · have he : i.val - l = (p i).val - u := by
      apply length_eq p i.isLt.le (p i).isLt.le
      intro x
      have hx := h x
      have hx' := ho x
      simp only [Bool.false_eq_true, ↓reduceIte] at hx'
      omega
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · have he : i.val - l = v - ((p i).val + 1) := by
      apply length_eq p i.isLt.le hv
      intro x
      have hx := h x
      have hx' := ho x
      simp only [↓reduceIte] at hx'
      omega
    simp only [↓reduceIte]
    omega

theorem width_sum (c : Cuts n) : ∑ k : c.ends, c.width k = c.last := by
  let t (k : c.ends) := span n (c.start k) k.val
  have disj : (↑(Finset.univ : Finset ↥c.ends) : Set ↥c.ends).PairwiseDisjoint t := by
    intro k _ l _ hkl
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hkl (Inside.unique (c := c) (i := x) (mem_span.mp hx) (mem_span.mp hy))
  have all : Finset.univ.biUnion t = span n 0 c.last := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_span, Nat.zero_le]
    exact ⟨fun ⟨k, hk⟩ => Inside.lt_last (c := c) (k := k) (i := i) (mem_span.mp hk),
      fun hi => (locate c i hi).imp fun _ h => mem_span.mpr h⟩
  calc
    _ = ∑ k : c.ends, (t k).card := Finset.sum_congr rfl fun k _ =>
      (card_span (c.start k) (c.bounds k k.property).2).symm
    _ = c.last := by rw [← Finset.card_biUnion disj, all, card_span _ (last_le c), Nat.sub_zero]

theorem same_last (B : BlockMap c d) : c.last = d.last := by
  rw [← width_sum c, ← width_sum d, ← B.perm.sum_comp c.width]
  exact Finset.sum_congr rfl fun j _ => B.size j

end Intervals

open Intervals

namespace Transport

/-- Transport of the positive Levi system in one direction. -/
def Maps (b : Family) (c d : Cuts n) (a : Signed n) : Prop :=
  ∀ r ∈ (level b c).pos, a.act r ∈ (level b d).pos

theorem undo (a : Signed n) (r : Lattice n) : a.inverse.act (a.act r) = r := by
  ext i
  cases hi : a.flip i <;> simp [Signed.act, Signed.inverse, hi]

theorem relative_iff : (level b c).Relative (level b d) a ↔
    Maps b c d a ∧ Maps b d c a.inverse := by
  constructor
  · intro ha
    refine ⟨fun r hr => ha.act_mem_pos_iff.mpr hr, ?_⟩
    intro r hr
    rw [← ha.2.2] at hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    rwa [undo]
  · rintro ⟨h, h'⟩
    refine ⟨(by intro e; cases b <;> cases e), fun x => ?_, ?_⟩
    · have id_act (x : Lattice n) : (Signed.identity n).act x = x := by
        ext i; simp [Signed.identity, Signed.act]
      exact (congrArg a.act (id_act x)).trans (id_act (a.act x)).symm
    · apply Finset.Subset.antisymm
      · exact Finset.image_subset_iff.mpr h
      · intro r hr
        refine Finset.mem_image.mpr ⟨a.inverse.act r, h' r hr, ?_⟩
        ext i
        cases hi : a.flip (a.perm.symm i) <;> simp [Signed.act, Signed.inverse, hi]

/-- On one axis the positive coroot is doubled for odd orthogonal groups. -/
theorem Maps.zero (h : Maps b c d a) {i : Fin n} (hi : (level b c).level i = 0) :
    (level b d).level (a.perm i) = 0 ∧ a.flip i = false := by
  cases b
  · have ht := Finset.mem_filter.mp (h (axis i) (Finset.mem_filter.mpr
      ⟨Coroot.positive_iff.mpr (.inr (.inr (.inr ⟨rfl, i, rfl⟩))),
        by simp only [axis, single_dotProduct, one_mul, hi]⟩))
    have hp := Coroot.height_pos ht.1
    have hz := ht.2
    rw [Coroot.act_axis] at hp hz
    cases hf : a.flip i <;> simp [hf, axis, single_dotProduct, neg_dotProduct] at hp hz ⊢ <;> omega
  · have ht := Finset.mem_filter.mp (h (axis i + axis i) (Finset.mem_filter.mpr
      ⟨Coroot.positive_iff.mpr (.inr (.inr (.inl ⟨rfl, i, rfl⟩))),
        by simp only [axis, add_dotProduct, single_dotProduct, one_mul, hi, add_zero]⟩))
    have hp := Coroot.height_pos ht.1
    have hz := ht.2
    rw [map_add, Coroot.act_axis] at hp hz
    cases hf : a.flip i <;>
      simp [hf, axis, add_dotProduct, single_dotProduct, neg_dotProduct] at hp hz ⊢ <;> omega

/-- A difference of two equally labelled axes forces a common sign and a
strict order on the image, reversed exactly when the sign is negative. -/
theorem ordered (h : Maps b c d a) (h' : Maps b d c a.inverse) {i j : Fin n}
    (hij : i < j) (he : (level b c).level i = (level b c).level j) :
    (level b d).level (a.perm i) = (level b d).level (a.perm j) ∧ a.flip i = a.flip j ∧
      (if a.flip i then a.perm j < a.perm i else a.perm i < a.perm j) := by
  have ht := Finset.mem_filter.mp (h (axis i - axis j) (Finset.mem_filter.mpr
    ⟨Coroot.positive_iff.mpr (.inl ⟨i, j, hij, rfl⟩),
      by simp only [axis, sub_dotProduct, single_dotProduct, one_mul, he, sub_self]⟩))
  have hp := Coroot.height_pos ht.1
  have hz := ht.2
  rw [map_sub, Coroot.act_axis, Coroot.act_axis] at hp hz
  have hi := nonneg b d (a.perm i)
  have hj := nonneg b d (a.perm j)
  have hi' : (level b d).level (a.perm i) = 0 → a.flip i = false := fun e => by
    simpa [Signed.inverse] using (h'.zero e).2
  have hj' : (level b d).level (a.perm j) = 0 → a.flip j = false := fun e => by
    simpa [Signed.inverse] using (h'.zero e).2
  cases fi : a.flip i <;> cases fj : a.flip j <;>
    simp [fi, fj, axis, sub_dotProduct, neg_dotProduct, single_dotProduct] at hp hz hi' hj' ⊢ <;>
    omega

theorem same_label (h : Maps b c d a) (h' : Maps b d c a.inverse) {i j : Fin n}
    (he : (level b c).level i = (level b c).level j) :
    (level b d).level (a.perm i) = (level b d).level (a.perm j) ∧ a.flip i = a.flip j ∧
      (i < j ↔ if a.flip j then a.perm j < a.perm i else a.perm i < a.perm j) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨hl, hf, ho⟩ := ordered h h' hij he
    exact ⟨hl, hf, iff_of_true hij (hf ▸ ho)⟩
  · simp
  · obtain ⟨hl, hf, ho⟩ := ordered h h' hij he.symm
    refine ⟨hl.symm, hf.symm, iff_of_false hij.not_gt ?_⟩
    cases e : a.flip j <;> simp only [e, Bool.false_eq_true, ↓reduceIte] at ho ⊢ <;>
      exact ho.not_gt

theorem same_label_iff (ha : (level b c).Relative (level b d) a) (i j : Fin n) :
    (level b c).level i = (level b c).level j ↔
      (level b d).level (a.perm i) = (level b d).level (a.perm j) := by
  obtain ⟨h, h'⟩ := relative_iff.mp ha
  refine ⟨fun he => (same_label h h' he).1, fun he => ?_⟩
  have hh : a.inverse.inverse = a := by ext x <;> simp [Signed.inverse]
  have ht := (same_label h' (by rwa [hh]) he).1
  simpa [Signed.inverse] using ht

theorem residual_iff (ha : (level b c).Relative (level b d) a) (i : Fin n) :
    c.last ≤ i.val ↔ d.last ≤ (a.perm i).val := by
  obtain ⟨h, h'⟩ := relative_iff.mp ha
  rw [← zero_iff b, ← zero_iff b]
  exact ⟨fun e => (h.zero e).1, fun e => by simpa [Signed.inverse] using (h'.zero e).1⟩

/-- The residual interval maps increasingly onto the residual interval. -/
theorem fixed (ha : (level b c).Relative (level b d) a) (hl : c.last = d.last)
    (i : Fin n) (hi : c.last ≤ i.val) : a.perm i = i ∧ a.flip i = false := by
  obtain ⟨h, h'⟩ := relative_iff.mp ha
  have hi' := residual b c i hi
  have hf := (h.zero hi').2
  refine ⟨Fin.ext ?_, hf⟩
  have htail (x : Fin n) : c.last ≤ x.val ∧ x.val < n ↔ d.last ≤ (a.perm x).val ∧ (a.perm x).val < n :=
    and_congr (residual_iff ha x) (iff_of_true x.isLt (a.perm x).isLt)
  have hpos := offset a.perm le_rfl htail i ⟨hi, i.isLt⟩ (a.flip i) fun x hx =>
    (same_label h h' ((residual b c x hx.1).trans hi'.symm)).2.2
  simp only [hf, Bool.false_eq_true, ↓reduceIte] at hpos
  omega

/-- A target interval pulls back to one whole source interval. -/
theorem preimage (ha : (level b c).Relative (level b d) a) (j : d.ends) :
    ∃ k : c.ends, ∀ i, Inside c k i ↔ Inside d j (a.perm i) := by
  obtain ⟨i, hi⟩ := a.perm.surjective (first d j)
  have hj : Inside d j (a.perm i) := hi.symm ▸ first_mem d j
  have ht : i.val < c.last := lt_of_not_ge fun h => hj.lt_last.not_ge ((residual_iff ha i).mp h)
  obtain ⟨k, hk⟩ := locate c i ht
  refine ⟨k, fun x => ?_⟩
  rw [hk.same_iff b, hj.same_iff b, same_label_iff ha]

theorem blocks (ha : (level b c).Relative (level b d) a) :
    ∃ p : ↥d.ends ≃ ↥c.ends, ∀ j i, Inside c (p j) i ↔ Inside d j (a.perm i) := by
  choose f hf using preimage ha
  have hinj : Function.Injective f := by
    intro j l he
    have h := first_mem c (f j)
    exact ((hf j _).mp h).unique ((hf l _).mp (he ▸ h))
  have hsurj : Function.Surjective f := by
    intro k
    have hi := first_mem c k
    have ht : (a.perm (first c k)).val < d.last :=
      lt_of_not_ge fun h => hi.lt_last.not_ge ((residual_iff ha _).mpr h)
    obtain ⟨j, hj⟩ := locate d _ ht
    exact ⟨j, ((hf j _).mpr hj).unique hi⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

theorem exists_blockMap (ha : (level b c).Relative (level b d) a) :
    ∃ B : BlockMap c d, Corresponds B a := by
  obtain ⟨p, hp⟩ := blocks ha
  have hw (j : d.ends) : c.width (p j) = d.width j :=
    length_eq a.perm (c.bounds _ (p j).property).2 (d.bounds _ j.property).2 (hp j)
  let B : BlockMap c d := ⟨p, hw, fun j => if a.flip (first c (p j)) then 1 else 0⟩
  refine ⟨B, same_last B, ?_, fixed ha (same_last B)⟩
  intro j i hi hi'
  have hi₀ : Inside c (p j) i := ⟨hi, hi'⟩
  obtain ⟨h, h'⟩ := relative_iff.mp ha
  have hf : a.flip i = a.flip (first c (p j)) :=
    (same_label h h' (((first_mem c (p j)).same_iff b i).mp hi₀)).2.1
  have hpos := offset a.perm (d.bounds _ j.property).2 (hp j) i hi₀ (a.flip i) fun x hx =>
    (same_label h h' ((hi₀.same_iff b x).mp hx)).2.2
  rw [hf] at hpos ⊢
  cases hs : a.flip (first c (p j)) <;> simp [B, BlockMap.position, hs] at hpos ⊢ <;> exact hpos

end Transport

namespace Coordinates

/-- The required image and sign at one source axis. -/
def Step (B : BlockMap c d) (i y : Fin n) (s : Bool) : Prop :=
  (∀ j, Inside c (B.perm j) i → y.val = B.position j i.val ∧ (s = true ↔ B.sign j ≠ 0)) ∧
    (c.last ≤ i.val → y = i ∧ s = false)

theorem step_iff : Corresponds B a ↔ ∀ i, Step B i (a.perm i) (a.flip i) := by
  constructor
  · exact fun h i => ⟨fun j hi => h.2.1 j i hi.1 hi.2, h.2.2 i⟩
  · exact fun h => ⟨same_last B, fun j i hi hi' => (h i).1 j ⟨hi, hi'⟩, fun i => (h i).2⟩

theorem cases_axis (B : BlockMap c d) (i : Fin n) :
    (∃ j, Inside c (B.perm j) i) ∨ c.last ≤ i.val := by
  rcases lt_or_ge i.val c.last with hi | hi
  · obtain ⟨k, hk⟩ := locate c i hi
    obtain ⟨j, rfl⟩ := B.perm.surjective k
    exact .inl ⟨j, hk⟩
  · exact .inr hi

variable {i y z : Fin n} {s t : Bool} {j : d.ends}

theorem bounds (h : Inside c (B.perm j) i) :
    d.start j ≤ B.position j i.val ∧ B.position j i.val < j.val := by
  have hw := B.size j
  rw [width_eq, width_eq] at hw
  unfold Inside at h
  simp only [BlockMap.position]
  split <;> omega

theorem Step.image (h : Step B i y s) (hi : Inside c (B.perm j) i) : Inside d j y := by
  unfold Inside
  rw [(h.1 j hi).1]
  exact bounds hi

theorem Step.iff_inside (h : Step B i y s) (j : d.ends) :
    Inside c (B.perm j) i ↔ Inside d j y := by
  refine ⟨h.image, fun hy => ?_⟩
  rcases cases_axis B i with ⟨l, hl⟩ | hi
  · exact (h.image hl).unique hy ▸ hl
  · have he := (h.2 hi).1
    have := hy.lt_last
    have := same_last B
    omega

theorem exists_step (B : BlockMap c d) (i : Fin n) : ∃ y s, Step B i y s := by
  rcases cases_axis B i with ⟨j, hj⟩ | hi
  · refine ⟨⟨B.position j i.val, (bounds hj).2.trans_le (d.bounds j j.property).2⟩,
      decide (B.sign j ≠ 0), ?_, fun hi => (hj.lt_last.not_ge hi).elim⟩
    intro l hl
    have h : j = l := B.perm.injective (hj.unique hl)
    subst l
    exact ⟨rfl, decide_eq_true_iff⟩
  · exact ⟨i, false, fun _ hj => (hj.lt_last.not_ge hi).elim, fun _ => ⟨rfl, rfl⟩⟩

theorem Step.unique (h : Step B i y s) (h' : Step B i z t) : y = z ∧ s = t := by
  rcases cases_axis B i with ⟨j, hj⟩ | hi
  · obtain ⟨hy, hs⟩ := h.1 j hj
    obtain ⟨hz, ht⟩ := h'.1 j hj
    exact ⟨Fin.ext (hy.trans hz.symm), Bool.eq_iff_iff.mpr (hs.trans ht.symm)⟩
  · exact ⟨(h.2 hi).1.trans (h'.2 hi).1.symm, (h.2 hi).2.trans (h'.2 hi).2.symm⟩

/-- Read the same signs in the opposite direction. -/
def back (B : BlockMap c d) : BlockMap d c where
  perm := B.perm.symm
  size k := by rw [← B.size, B.perm.apply_symm_apply]
  sign k := B.sign (B.perm.symm k)

theorem Step.reverse (h : Step B i y s) : Step (back B) y i s := by
  constructor
  · intro k hk
    obtain ⟨j, rfl⟩ := B.perm.surjective k
    have hy : Inside d j y := by simpa [back] using hk
    have hi := (h.iff_inside j).mpr hy
    obtain ⟨he, hs⟩ := h.1 j hi
    refine ⟨?_, by simpa [back] using hs⟩
    simp only [BlockMap.position, back, Equiv.symm_apply_apply] at he ⊢
    have hw := B.size j
    rw [width_eq, width_eq] at hw
    unfold Inside at hi hy
    split at he <;> simp only [*, ↓reduceIte] <;> omega
  · intro hy
    rcases cases_axis B i with ⟨j, hj⟩ | hi
    · exact ((h.image hj).lt_last.not_ge hy).elim
    · exact ⟨(h.2 hi).1.symm, (h.2 hi).2⟩

theorem inverse (h : Corresponds B a) : Corresponds (back B) a.inverse := by
  apply step_iff.mpr
  intro y
  have hr := (step_iff.mp h (a.perm.symm y)).reverse
  simpa [Signed.inverse] using hr

theorem unique_signed (B : BlockMap c d) : ∃! a, Corresponds B a := by
  choose p f h using exists_step B
  have hinj : Function.Injective p := by
    intro i j e
    have hi := (h i).reverse
    rw [e] at hi
    exact (hi.unique (h j).reverse).1
  let a : Signed n := ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj), f⟩
  refine ⟨a, step_iff.mpr h, fun a' h' => ?_⟩
  have he (i : Fin n) := (step_iff.mp h' i).unique (h i)
  exact Signed.ext (Equiv.ext fun i => (he i).1) (funext fun i => (he i).2)

theorem unique_blockMap {C : BlockMap c d} (h : Corresponds B a) (h' : Corresponds C a) :
    B = C := by
  have perm : B.perm = C.perm := by
    apply Equiv.ext
    intro j
    obtain ⟨i, hi⟩ := a.perm.surjective (first d j)
    have hj : Inside d j (a.perm i) := hi.symm ▸ first_mem d j
    exact (((step_iff.mp h i).iff_inside j).mpr hj).unique
      (((step_iff.mp h' i).iff_inside j).mpr hj)
  have sign : B.sign = C.sign := by
    funext j
    let i := first c (B.perm j)
    have hi : Inside c (B.perm j) i := first_mem _ _
    have hi' : Inside c (C.perm j) i := by rw [← perm]; exact hi
    have he := ((step_iff.mp h i).1 j hi).2.symm.trans ((step_iff.mp h' i).1 j hi').2
    exact (show ∀ x y : ZMod 2, (x ≠ 0 ↔ y ≠ 0) → x = y by decide) _ _ he
  cases B
  cases C
  congr

end Coordinates

open Coordinates

namespace Transport

theorem diff_mem {i j : Fin n} (hij : i < j) (he : (level b c).level i = (level b c).level j) :
    axis i - axis j ∈ (level b c).pos :=
  Finset.mem_filter.mpr ⟨Coroot.positive_iff.mpr (.inl ⟨i, j, hij, rfl⟩),
    by simp only [axis, sub_dotProduct, single_dotProduct, one_mul, he, sub_self]⟩

theorem fixed_axis (h : Corresponds B a) {i : Fin n} (hi : (level b c).level i = 0) :
    a.act (axis i) = axis i ∧ (level b d).level i = 0 := by
  have ht := (zero_iff b c i).mp hi
  obtain ⟨hp, hf⟩ := h.2.2 i ht
  exact ⟨by simp [Coroot.act_axis, hp, hf], residual b d i (h.1 ▸ ht)⟩

theorem map_diff (h : Corresponds B a) {i j : Fin n} (hij : i < j)
    (he : (level b c).level i = (level b c).level j) :
    a.act (axis i - axis j) ∈ (level b d).pos := by
  rw [map_sub]
  rcases cases_axis B i with ⟨k, hi⟩ | hi
  · have hj := (hi.same_iff b j).mpr he.symm
    have si := step_iff.mp h i
    have sj := step_iff.mp h j
    have ht := ((si.image hi).same_iff b _).mp (sj.image hj)
    obtain ⟨pi, fi⟩ := si.1 k hi
    obtain ⟨pj, fj⟩ := sj.1 k hj
    simp only [BlockMap.position] at pi pj
    have hs := B.size k
    rw [width_eq, width_eq] at hs
    unfold Inside at hi hj
    rw [Coroot.act_axis, Coroot.act_axis]
    by_cases hk : B.sign k = 0
    · simp only [fi, fj, hk, ne_eq, not_true_eq_false, ↓reduceIte] at pi pj ⊢
      exact diff_mem (by omega) ht.symm
    · simp only [fi.mpr hk, fj.mpr hk, hk, ↓reduceIte, neg_sub_neg] at pi pj ⊢
      exact diff_mem (by omega) ht
  · obtain ⟨ei, zi⟩ := fixed_axis h (residual b c i hi)
    obtain ⟨ej, zj⟩ := fixed_axis h (he.symm.trans (residual b c i hi))
    rw [ei, ej]
    exact diff_mem hij (zi.trans zj.symm)

theorem map_sum (h : Corresponds B a) {i j : Fin n}
    (hp : axis i + axis j ∈ positive (kind b) n)
    (he : (level b c).level i + (level b c).level j = 0) :
    a.act (axis i + axis j) ∈ (level b d).pos := by
  have := nonneg b c i
  have := nonneg b c j
  obtain ⟨ei, zi⟩ := fixed_axis h (i := i) (b := b) (by omega)
  obtain ⟨ej, zj⟩ := fixed_axis h (i := j) (b := b) (by omega)
  rw [map_add, ei, ej]
  exact Finset.mem_filter.mpr ⟨hp,
    by simp only [axis, add_dotProduct, single_dotProduct, one_mul, zi, zj, add_zero]⟩

theorem maps_of_corresponds (h : Corresponds B a) (b : Family) : Maps b c d a := by
  intro r hr
  obtain ⟨hp, hz⟩ := Finset.mem_filter.mp hr
  rcases Coroot.positive_iff.mp hp with ⟨i, j, hij, rfl⟩ | ⟨_, i, j, _, rfl⟩ |
    ⟨_, i, rfl⟩ | ⟨_, i, rfl⟩
  · apply map_diff h hij
    simpa only [axis, sub_dotProduct, single_dotProduct, one_mul, sub_eq_zero] using hz
  · exact map_sum h hp (by simpa only [axis, add_dotProduct, single_dotProduct, one_mul] using hz)
  · exact map_sum h hp (by simpa only [axis, add_dotProduct, single_dotProduct, one_mul] using hz)
  · simp only [axis, single_dotProduct, one_mul] at hz
    obtain ⟨ei, zi⟩ := fixed_axis h hz
    rw [ei]
    exact Finset.mem_filter.mpr ⟨hp, by simp only [axis, single_dotProduct, one_mul, zi]⟩

end Transport

/-- Signed block transport preserves the positive Levi coroots in both directions. -/
theorem Corresponds.relative (h : Corresponds B a) (b : Family) :
    (level b c).Relative (level b d) a :=
  Transport.relative_iff.mpr
    ⟨Transport.maps_of_corresponds h b, Transport.maps_of_corresponds (Coordinates.inverse h) b⟩

/-- Classification of the based signed permutations between two flags of type B or C. -/
theorem rangeStatement : RangeStatement := by
  intro b n c d
  refine ⟨?_, unique_signed, fun _ _ h => h.relative b⟩
  intro a ha
  obtain ⟨B, h⟩ := Transport.exists_blockMap ha
  exact ⟨B, h, fun _ h' => unique_blockMap h' h⟩

end Langlands.Endoscopy.ClassicalTits.BC
