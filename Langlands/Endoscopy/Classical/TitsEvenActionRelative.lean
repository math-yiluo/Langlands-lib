import Langlands.Endoscopy.Classical.TitsEvenActionCharts

/-! # Relative signed permutations of type D attached to signed block maps -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even.Chart

open EvenOrthogonal (Cuts StandardFlag)
open SplitBC.LeviBlocks (end_le_last)
open Tempered (SignedBlocks)

universe u v

/-! ### The sign change of the last axis -/

section Last

variable {n : ℕ}

theorem swapLast_comp_swapLast (a : Signed n) :
    (swapLast n).comp ((swapLast n).comp a) = a := by
  ext i
  · rfl
  · simp [Signed.comp, swapLast]

theorem changeLast_changeLast (z : ZMod 2) (a : Signed n) :
    changeLast z (changeLast z a) = a := by
  unfold changeLast
  split_ifs
  · rfl
  · exact swapLast_comp_swapLast a

theorem changeLast_perm (z : ZMod 2) (a : Signed n) : (changeLast z a).perm = a.perm := by
  unfold changeLast
  split_ifs <;> rfl

theorem changeLast_flip (z : ZMod 2) (a : Signed n) (i : Fin n) :
    (changeLast z a).flip i =
      (a.flip i ^^ (decide ((a.perm i).val + 1 = n) && decide (z ≠ 0))) := by
  unfold changeLast
  split_ifs with h <;> simp [h, Signed.comp, swapLast]

theorem xor_tail {b : Bool} {P Q : Prop} [Decidable P] [Decidable Q] (h : b = true ↔ P ∧ Q) :
    (b ^^ (decide P && decide Q)) = false := by
  by_cases hP : P <;> by_cases hQ : Q <;> cases b <;> simp_all

theorem xor_off {b : Bool} {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬ (P ∧ Q)) :
    (b ^^ (decide P && decide Q)) = b := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all

/-- An axis before a fixed tail containing the last axis is not sent to the last axis. -/
theorem perm_ne_last {a : Signed n} {L : ℕ} (hL : L < n)
    (ht : ∀ i : Fin n, L ≤ i.val → a.perm i = i) {i : Fin n} (hi : i.val < L) :
    (a.perm i).val + 1 ≠ n := by
  intro e
  let l : Fin n := ⟨n - 1, by omega⟩
  have hl : a.perm l = l := ht l (by simp only [l]; omega)
  have he : a.perm i = a.perm l := by rw [hl]; exact Fin.ext (by simp only [l]; omega)
  have := congrArg Fin.val (a.perm.injective he)
  simp only [l] at this
  omega

end Last

/-! ### Type D correspondence and type B/C correspondence -/

section Correspondence

variable {n : ℕ} {c d : Cuts n} {B : BlockMap c d} {z : ZMod 2}

/-- Removing the residual sign change gives a type B/C correspondence. -/
theorem bc_of_corresponds {a : Signed n} (ha : Corresponds B z a) :
    BC.Corresponds B (changeLast z a) := by
  obtain ⟨hl, hz, hm, ht⟩ := ha
  refine ⟨hl, fun j i h1 h2 => ?_, fun i hi => ?_⟩
  · obtain ⟨hp, hf⟩ := hm j i h1 h2
    refine ⟨by rw [changeLast_perm]; exact hp, ?_⟩
    rw [changeLast_flip, xor_off]
    · exact hf
    · rintro ⟨e, hz0⟩
      have hc := hz (of_decide_eq_true (by simpa using hz0))
      exact perm_ne_last hc (fun x hx => (ht x hx).1)
        (h2.trans_le (end_le_last c (B.perm j).property)) e
  · obtain ⟨hp, hf⟩ := ht i hi
    refine ⟨by rw [changeLast_perm]; exact hp, ?_⟩
    rw [changeLast_flip, hp]
    exact xor_tail hf

/-- Adding a residual sign change to a type B/C correspondence. -/
theorem corresponds_of_bc {b : Signed n} (hb : BC.Corresponds B b) (hz : z ≠ 0 → c.last < n) :
    Corresponds B z (changeLast z b) := by
  obtain ⟨hl, hm, ht⟩ := hb
  refine ⟨hl, hz, fun j i h1 h2 => ?_, fun i hi => ?_⟩
  · obtain ⟨hp, hf⟩ := hm j i h1 h2
    refine ⟨by rw [changeLast_perm]; exact hp, ?_⟩
    rw [changeLast_flip, xor_off]
    · exact hf
    · rintro ⟨e, hz0⟩
      have hc := hz (of_decide_eq_true (by simpa using hz0))
      exact perm_ne_last hc (fun x hx => (ht x hx).1)
        (h2.trans_le (end_le_last c (B.perm j).property)) e
  · obtain ⟨hp, hf⟩ := ht i hi
    refine ⟨by rw [changeLast_perm]; exact hp, ?_⟩
    rw [changeLast_flip, hp, hf]
    by_cases h1 : i.val + 1 = n <;> by_cases h2 : z = 0 <;> simp [h1, h2]

/-- The sign changes of a type B/C correspondence are the axes of the flipped blocks. -/
theorem bc_parity {b : Signed n} (hb : BC.Corresponds B b) :
    (b.flips.card : ZMod 2) = B.parity := by
  let t (j : ↥d.ends) : Finset (Fin n) := BC.Intervals.span n (c.start (B.perm j)) (B.perm j).val
  have hfl : b.flips = (Finset.univ.filter fun j => B.sign j ≠ 0).biUnion t := by
    ext i
    simp only [Signed.flips, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      t, BC.Intervals.mem_span]
    constructor
    · intro hf
      rcases lt_or_ge i.val c.last with hi | hi
      · obtain ⟨k, hk⟩ := BC.Intervals.locate c i hi
        have h1 : c.start (B.perm (B.perm.symm k)) ≤ i.val := by simpa using hk.1
        have h2 : i.val < (B.perm (B.perm.symm k)).val := by simpa using hk.2
        exact ⟨B.perm.symm k, (hb.2.1 _ i h1 h2).2.mp hf, h1, h2⟩
      · rw [(hb.2.2 i hi).2] at hf
        exact absurd hf (by decide)
    · rintro ⟨j, hs, h1, h2⟩
      exact (hb.2.1 j i h1 h2).2.mpr hs
  have hdisj : ((Finset.univ.filter fun j => B.sign j ≠ 0 : Finset ↥d.ends) :
      Set ↥d.ends).PairwiseDisjoint t := by
    intro j _ j' _ hjj
    refine Finset.disjoint_left.mpr fun x hx hy => hjj (B.perm.injective ?_)
    exact BC.Intervals.Inside.unique (BC.Intervals.mem_span.mp hx)
      (BC.Intervals.mem_span.mp hy)
  rw [hfl, Finset.card_biUnion hdisj, Nat.cast_sum, BlockMap.parity, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [t]
  rw [BC.Intervals.card_span _ (c.bounds _ (B.perm j).property).2]
  have hw : (B.perm j).val - c.start (B.perm j) = d.width j := B.size j
  rw [hw]
  rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (B.sign j) with h | h <;> simp [h]

end Correspondence

section Parity

variable {m : ℕ}

theorem parity_succ {c d : Cuts (m + 1)} {B : BlockMap c d} {z : ZMod 2} {a : Signed (m + 1)}
    (ha : Corresponds B z a) : (a.flips.card : ZMod 2) = B.parity + z := by
  have h := bc_parity (bc_of_corresponds ha)
  rw [changeLast_parity] at h
  have hz : ∀ t : ZMod 2, t + t = 0 := by decide
  rw [← h, add_assoc, hz, add_zero]

/-- Decomposition of a type D correspondence on the GL blocks of a flag without wing. -/
theorem decompose {c c' : Cuts m} {B : BlockMap c c'} {z : ZMod 2} {a : Signed (m + 1)}
    (ha : Corresponds B z a) : ∃ b, BC.Corresponds (widen B) b ∧ a = changeLast z b :=
  ⟨changeLast z a, bc_of_corresponds (B := widen B) ha, (changeLast_changeLast z a).symm⟩

theorem block_parity {c c' : Cuts m} {B : BlockMap c c'} {z : ZMod 2} {a : Signed (m + 1)}
    (ha : Corresponds B z a) : (a.flips.card : ZMod 2) = B.parity + z :=
  parity_succ (B := widen B) ha

theorem wing_parity {c c' : Cuts m} {B : BlockMap c.finish c'.finish} {a : Signed (m + 1)}
    (ha : Corresponds B 0 a) : (a.flips.card : ZMod 2) = B.parity := by
  simpa using parity_succ ha

end Parity

/-! ### Transport of positive Levi coroots -/

section Coroots

variable {n : ℕ}

theorem identity_act (x : Lattice n) : (Signed.identity n).act x = x := by
  ext i
  simp [Signed.act, Signed.identity]

theorem swapLast_act (x : Lattice n) (i : Fin n) :
    (swapLast n).act x i = if i.val + 1 = n then -x i else x i := by
  simp [Signed.act, swapLast]

theorem act_swapLast {a : Signed n} (ha : ∀ i : Fin n, i.val + 1 = n → a.perm i = i)
    (x : Lattice n) : a.act ((swapLast n).act x) = (swapLast n).act (a.act x) := by
  rw [← Coroot.act_comp, ← Coroot.act_comp]
  have hl (i : Fin n) : (a.perm i).val + 1 = n ↔ i.val + 1 = n := by
    constructor
    · intro h
      have he : a.perm i = i := a.perm.injective (ha _ h)
      rw [he] at h
      exact h
    · intro h
      rw [ha i h]
      exact h
  have hc : a.comp (swapLast n) = (swapLast n).comp a := by
    ext i
    · rfl
    · simp only [Signed.comp, swapLast, Equiv.refl_apply]
      by_cases h : i.val + 1 = n
      · simp [h, (hl i).mpr h]
      · simp [h, mt (hl i).mp h]
  rw [hc]

theorem positive_even_sub {r : Lattice n} (h : r ∈ positive .even n) :
    r ∈ positive .symplectic n := by
  rcases Coroot.positive_iff.mp h with ⟨i, j, hij, rfl⟩ | ⟨_, i, j, hij, rfl⟩ | ⟨hk, _⟩ |
    ⟨hk, _⟩
  · exact Coroot.positive_iff.mpr (.inl ⟨i, j, hij, rfl⟩)
  · exact Coroot.positive_iff.mpr (.inr (.inl ⟨by decide, i, j, hij, rfl⟩))
  · cases hk
  · cases hk

theorem swapLast_mem_positive {r : Lattice n} (hr : r ∈ positive .even n) :
    (swapLast n).act r ∈ positive .even n := by
  rcases Coroot.positive_iff.mp hr with ⟨i, j, hij, rfl⟩ | ⟨_, i, j, hij, rfl⟩ | ⟨hk, _⟩ |
    ⟨hk, _⟩
  · have hi : ¬ (i.val + 1 = n) := by
      have := j.isLt
      rw [Fin.lt_def] at hij
      omega
    rw [map_sub, Coroot.act_axis, Coroot.act_axis]
    by_cases hj : j.val + 1 = n
    · simp only [swapLast, hi, hj, decide_true, decide_false, Equiv.refl_apply,
        Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add]
      exact Coroot.positive_iff.mpr (.inr (.inl ⟨by decide, i, j, hij, rfl⟩))
    · simp only [swapLast, hi, hj, decide_false, Equiv.refl_apply, Bool.false_eq_true,
        ↓reduceIte]
      exact hr
  · have hi : ¬ (i.val + 1 = n) := by
      have := j.isLt
      rw [Fin.lt_def] at hij
      omega
    rw [map_add, Coroot.act_axis, Coroot.act_axis]
    by_cases hj : j.val + 1 = n
    · simp only [swapLast, hi, hj, decide_true, decide_false, Equiv.refl_apply,
        Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg]
      exact Coroot.positive_iff.mpr (.inl ⟨i, j, hij, rfl⟩)
    · simp only [swapLast, hi, hj, decide_false, Equiv.refl_apply, Bool.false_eq_true,
        ↓reduceIte]
      exact hr
  · cases hk
  · cases hk

theorem dot_swapLast (r l : Lattice n) :
    dotProduct ((swapLast n).act r) l = dotProduct r ((swapLast n).act l) := by
  simp only [dotProduct, swapLast_act]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- A type B/C relative signed permutation is relative for a type D Levi with the same
level, when it commutes with the Galois action. -/
theorem relative_of_bc {c : Cuts n} {L : Levi .even n} {a : Signed n}
    (hrel : (BC.level .sp c).Relative (BC.level .sp c) a)
    (hl : L.level = (BC.level .sp c).level)
    (hg : ∀ x, a.act (L.galois.act x) = L.galois.act (a.act x)) : L.Relative L a := by
  refine ⟨fun h => absurd h (by decide), hg, ?_⟩
  have hsub : L.pos.image a.act ⊆ L.pos := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hp, hz⟩ := Finset.mem_filter.mp hr
    have hbc : r ∈ (BC.level .sp c).pos :=
      Finset.mem_filter.mpr ⟨positive_even_sub hp, by rw [← hl]; exact hz⟩
    have him : a.act r ∈ (BC.level .sp c).pos := by
      rw [← hrel.2.2]
      exact Finset.mem_image_of_mem _ hbc
    obtain ⟨hp', hz'⟩ := Finset.mem_filter.mp him
    refine Finset.mem_filter.mpr ⟨?_, by rw [hl]; exact hz'⟩
    rcases Coroot.act_sign (k := .even) (fun h => absurd h (by decide)) hp with h | h
    · exact h
    · have hn := Coroot.neg_not_pos (positive_even_sub h)
      rw [neg_neg] at hn
      exact absurd hp' hn
  exact Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injective _ (Coroot.act_injective a)])

theorem relative_of_pos {L L' : Levi .even n} {a : Signed n} (hp : L'.pos = L.pos)
    (hg : L'.galois = L.galois) (h : L.Relative L a) : L'.Relative L' a := by
  obtain ⟨hv, hgal, hpos⟩ := h
  refine ⟨hv, ?_, ?_⟩
  · rw [hg]; exact hgal
  · rw [hp]; exact hpos

/-- The sign change of a last axis of level zero preserves relativity. -/
theorem relative_swapLast {L : Levi .even n} {a : Signed n} (h : L.Relative L a)
    (hlev : ∀ i : Fin n, i.val + 1 = n → L.level i = 0)
    (hgS : ∀ x, (swapLast n).act (L.galois.act x) = L.galois.act ((swapLast n).act x)) :
    L.Relative L ((swapLast n).comp a) := by
  obtain ⟨_, hgal, hpos⟩ := h
  refine ⟨fun h => absurd h (by decide), fun x => ?_, ?_⟩
  · simp only [Coroot.act_comp]
    rw [hgal, hgS]
  · have hfix : (swapLast n).act L.level = L.level := by
      ext i
      rw [swapLast_act]
      split_ifs with hi
      · rw [hlev i hi, neg_zero]
      · rfl
    have hS : L.pos.image (swapLast n).act = L.pos := by
      refine Finset.eq_of_subset_of_card_le ?_
        (by rw [Finset.card_image_of_injective _ (Coroot.act_injective _)])
      intro y hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hp, hz⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨swapLast_mem_positive hp, by rw [dot_swapLast, hfix]; exact hz⟩
    have hc : ((swapLast n).comp a).act = (swapLast n).act ∘ a.act :=
      funext fun x => Coroot.act_comp _ _ x
    rw [hc, ← Finset.image_image, hpos, hS]

/-- Two levels give the same positive Levi coroots when they agree off the last axis up to the
shift by one, and the last axis has level zero, resp. `±1`. -/
theorem dot_iff {l l₀ : Lattice n} (h0 : ∀ i : Fin n, 0 ≤ l₀ i)
    (hpos : ∀ i : Fin n, i.val + 1 < n → 0 < l₀ i) (hlast : ∀ i : Fin n, i.val + 1 = n → l₀ i = 0)
    (hl : ∀ i : Fin n, i.val + 1 < n → l i = l₀ i + 1)
    (hll : ∀ i : Fin n, i.val + 1 = n → l i = 1 ∨ l i = -1)
    {r : Lattice n} (hr : r ∈ positive .even n) : dotProduct r l = 0 ↔ dotProduct r l₀ = 0 := by
  rcases Coroot.positive_iff.mp hr with ⟨i, j, hij, rfl⟩ | ⟨_, i, j, hij, rfl⟩ | ⟨hk, _⟩ |
    ⟨hk, _⟩
  · simp only [axis, sub_dotProduct, single_dotProduct, one_mul]
    have hi : i.val + 1 < n := by have := j.isLt; rw [Fin.lt_def] at hij; omega
    have h1 := hl i hi
    have h2 := hpos i hi
    rcases Nat.lt_or_ge (j.val + 1) n with hj | hj
    · have h3 := hl j hj
      constructor <;> intro <;> omega
    · have hj' : j.val + 1 = n := by have := j.isLt; omega
      have h3 := hlast j hj'
      rcases hll j hj' with h4 | h4 <;> constructor <;> intro <;> omega
  · simp only [axis, add_dotProduct, single_dotProduct, one_mul]
    have hi : i.val + 1 < n := by have := j.isLt; rw [Fin.lt_def] at hij; omega
    have h1 := hl i hi
    have h2 := hpos i hi
    have h5 := h0 j
    rcases Nat.lt_or_ge (j.val + 1) n with hj | hj
    · have h3 := hl j hj
      constructor <;> intro <;> omega
    · have hj' : j.val + 1 = n := by have := j.isLt; omega
      have h3 := hlast j hj'
      rcases hll j hj' with h4 | h4 <;> constructor <;> intro <;> omega
  · cases hk
  · cases hk

end Coroots

/-! ### Levels of standard flags -/

section Levels

variable {m : ℕ}

theorem cutLabel_widen (c : Cuts m) (i : Fin (m + 1)) :
    SplitBC.cutLabel .sp c.widen (SplitBC.row .sp i) =
      ((c.ends.filter (· ≤ i.val)).card : ℤ) - c.ends.card := by
  unfold SplitBC.cutLabel
  have hl : c.widen.last = c.last := rfl
  have hle := SplitBC.last_le c
  change (if i.val < c.widen.last then _ else _) = _
  rw [hl]
  split_ifs with h h'
  · rfl
  · exfalso
    rw [Fin.val_rev] at h'
    simp only [SplitBC.size, SplitBC.row] at h'
    omega
  · rw [Finset.filter_true_of_mem fun k hk => (end_le_last c hk).trans (not_lt.mp h)]
    simp

theorem cutLabel_finish (c : Cuts m) (i : Fin (m + 1)) :
    SplitBC.cutLabel .sp c.finish (SplitBC.row .sp i) =
      ((c.ends.filter (· ≤ i.val)).card : ℤ) - c.ends.card - 1 := by
  unfold SplitBC.cutLabel
  have hnot : m + 1 ∉ c.ends := fun h => by have := (c.bounds _ h).2; omega
  have hi : (SplitBC.row .sp i : SplitBC.Index .sp (m + 1)).val < c.finish.last := by
    rw [EvenOrthogonal.Cuts.last_finish]
    exact i.isLt
  rw [ite_eq_left hi]
  change (((insert (m + 1) c.ends).filter (· ≤ i.val)).card : ℤ) - (insert (m + 1) c.ends).card = _
  rw [Finset.filter_insert, ite_eq_right (by have := i.isLt; omega),
    Finset.card_insert_of_notMem hnot]
  push_cast
  ring

theorem level_finish (c : Cuts m) (i : Fin (m + 1)) :
    (BC.level .sp c.finish).level i = (BC.level .sp c.widen).level i + 1 := by
  change -SplitBC.cutLabel .sp c.finish (SplitBC.row .sp i) =
    -SplitBC.cutLabel .sp c.widen (SplitBC.row .sp i) + 1
  rw [cutLabel_finish, cutLabel_widen]
  ring

variable {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K] {d : Fˣ}

open Classical in
theorem level_none (c : Cuts m) (r : K) :
    (level (⟨c, none⟩ : StandardFlag m d) r).level = (BC.level .sp c.widen).level := by
  funext i
  change (if i.val = m ∧ Turned (⟨c, none⟩ : StandardFlag m d) r then 1 else -1) *
    SplitBC.cutLabel .sp c.widen (SplitBC.row .sp i) = -SplitBC.cutLabel .sp c.widen _
  rw [ite_eq_right (by rintro ⟨_, w, hw, _⟩; cases hw)]
  ring

open Classical in
theorem level_some (c : Cuts m) (w : {w : F // w ^ 2 = d.val}) (r : K) (i : Fin (m + 1)) :
    (level (⟨c, some w⟩ : StandardFlag m d) r).level i =
      (if i.val = m ∧ Turned (⟨c, some w⟩ : StandardFlag m d) r then 1 else -1) *
        -((BC.level .sp c.widen).level i + 1) := by
  rw [← level_finish]
  change _ = _ * - -SplitBC.cutLabel .sp c.finish (SplitBC.row .sp i)
  rw [neg_neg]
  rfl

theorem galois_perm (s : StandardFlag m d) (r : K) (i : Fin (m + 1)) :
    (level s r).galois.perm i = i := by
  unfold level
  split_ifs <;> rfl

theorem galois_comm (s : StandardFlag m d) (r : K) {a : Signed (m + 1)}
    (ha : ∀ i : Fin (m + 1), i.val + 1 = m + 1 → a.perm i = i) (x : Lattice (m + 1)) :
    a.act ((level s r).galois.act x) = (level s r).galois.act (a.act x) := by
  unfold level
  split_ifs
  · simp only [identity_act]
  · exact act_swapLast ha x

theorem galois_swapLast (s : StandardFlag m d) (r : K) (x : Lattice (m + 1)) :
    (swapLast (m + 1)).act ((level s r).galois.act x) =
      (level s r).galois.act ((swapLast (m + 1)).act x) :=
  (galois_comm s r (a := swapLast (m + 1)) (fun _ _ => rfl) x)

/-- A wing after the last cut `m` does not change the positive Levi coroots. -/
theorem pos_wing (c : Cuts m) (hc : c.last = m) (w : {w : F // w ^ 2 = d.val}) (r : K) :
    (level (⟨c, some w⟩ : StandardFlag m d) r).pos = (level (⟨c, none⟩ : StandardFlag m d) r).pos := by
  refine Finset.filter_congr fun x hx => ?_
  rw [level_none]
  have hw : (c.widen).last = m := hc
  refine dot_iff (fun i => BC.Intervals.nonneg .sp c.widen i) (fun i hi => ?_) (fun i hi => ?_)
    (fun i hi => ?_) (fun i hi => ?_) hx
  · have := BC.Intervals.nonneg .sp c.widen i
    have h2 : ¬ c.widen.last ≤ i.val := by omega
    have h3 := mt (BC.Intervals.zero_iff .sp c.widen i).mp h2
    omega
  · exact BC.Intervals.residual .sp c.widen i (by omega)
  · rw [level_some, ite_eq_right (fun h => absurd h.1 (by omega))]
    ring
  · rw [level_some, BC.Intervals.residual .sp c.widen i (by omega)]
    split_ifs <;> simp

end Levels

/-! ### Existence of the relative signed permutations -/

section Existence

variable {m : ℕ} {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K] {d : Fˣ}

/-- On a flag without wing, or with a wing after the last cut `m`, every signed block
permutation is realized by a relative signed permutation with residual sign its parity. -/
theorem block_exists (s : StandardFlag m d) (hs : s.wing = none ∨ s.cuts.last = m) (r : K)
    (D : SignedBlocks s.cuts.width) :
    ∃ a : Signed (m + 1), Corresponds (BlockMap.ofSelf D) D.parity a ∧
      (level s r).Relative (level s r) a := by
  obtain ⟨c, w⟩ := s
  obtain ⟨b, hb, -⟩ := BC.Coordinates.unique_signed (widen (BlockMap.ofSelf D))
  have hfix : ∀ i : Fin (m + 1), i.val + 1 = m + 1 → b.perm i = i := fun i hi =>
    (hb.2.2 i (by have := SplitBC.last_le c; change c.last ≤ i.val; omega)).1
  have hrel : (level (⟨c, none⟩ : StandardFlag m d) r).Relative
      (level (⟨c, none⟩ : StandardFlag m d) r) (changeLast D.parity b) := by
    have h0 := relative_of_bc (hb.relative .sp) (level_none c r)
      (galois_comm (⟨c, none⟩ : StandardFlag m d) r hfix)
    unfold changeLast
    split_ifs
    · exact h0
    · refine relative_swapLast h0 (fun i hi => ?_) (galois_swapLast (⟨c, none⟩ : StandardFlag m d) r)
      rw [level_none]
      exact BC.Intervals.residual .sp c.widen i
        (by have := SplitBC.last_le c; change c.last ≤ i.val; omega)
  refine ⟨changeLast D.parity b,
    corresponds_of_bc (B := widen (BlockMap.ofSelf D)) hb
      (fun _ => by have := SplitBC.last_le c; change c.last < m + 1; omega), ?_⟩
  cases w with
  | none => exact hrel
  | some w =>
    have hc : c.last = m := hs.resolve_left (by simp)
    exact relative_of_pos (pos_wing c hc w r) rfl hrel

/-- On a flag with the wing `w` mapping to `r`, every signed block permutation of the
completed cuts is realized by a relative signed permutation without residual sign. -/
theorem wing_exists [NeZero (2 : K)] (c : Cuts m) (w : {w : F // w ^ 2 = d.val}) {r : K}
    (hr : algebraMap F K w.val = r) (D : SignedBlocks c.finish.width) :
    ∃ a : Signed (m + 1), Corresponds (BlockMap.ofSelf D) 0 a ∧
      (level (⟨c, some w⟩ : StandardFlag m d) r).Relative
        (level (⟨c, some w⟩ : StandardFlag m d) r) a := by
  obtain ⟨b, hb, -⟩ := BC.Coordinates.unique_signed (BlockMap.ofSelf D)
  refine ⟨b, ?_, ?_⟩
  · simpa [changeLast] using corresponds_of_bc (z := 0) hb (fun h => absurd rfl h)
  · have hT : ¬ Turned (⟨c, some w⟩ : StandardFlag m d) r := by
      rintro ⟨w', hw', he⟩
      cases hw'
      rw [hr] at he
      have h2 : (2 : K) * r = 0 := by linear_combination he
      have hr0 : r = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [hr0, map_eq_zero_iff _ (algebraMap F K).injective] at hr
      exact EvenOrthogonal.MatrixModel.wing_ne_zero w hr
    have hl : (level (⟨c, some w⟩ : StandardFlag m d) r).level = (BC.level .sp c.finish).level := by
      funext i
      classical
      change (if i.val = m ∧ Turned (⟨c, some w⟩ : StandardFlag m d) r then 1 else -1) *
        SplitBC.cutLabel .sp c.finish (SplitBC.row .sp i) = -SplitBC.cutLabel .sp c.finish _
      rw [ite_eq_right (fun h => hT h.2)]
      ring
    have hsq : IsSquare d.val := ⟨w.val, by rw [← sq]; exact w.property.symm⟩
    refine relative_of_bc (hb.relative .sp) hl fun x => ?_
    have hg : (level (⟨c, some w⟩ : StandardFlag m d) r).galois = Signed.identity (m + 1) := by
      simp [level, hsq]
    rw [hg, identity_act, identity_act]

end Existence

end Langlands.Endoscopy.ClassicalTits.Even.Chart
