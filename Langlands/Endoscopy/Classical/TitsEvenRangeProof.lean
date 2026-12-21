import Langlands.Endoscopy.Classical.TitsEvenAction
import Langlands.Endoscopy.Classical.TitsBlocksProof
import Langlands.Endoscopy.Classical.TitsRootActionProof
import Langlands.Endoscopy.Classical.TitsMatrixProof

/-! # Based signed permutations of even orthogonal flags -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even

open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (cells)
open BC.Intervals

namespace Chart

variable {n m : ℕ} {F K : Type*} [Field F] [Field K] [Algebra F K]
  {d : Fˣ} {s t : StandardFlag m d} {r : K}

/-- Change just the last sign by the given bit. -/
def reflect (n : ℕ) (z : ZMod 2) : Signed n :=
  ⟨Equiv.refl _, fun i => decide (i.val + 1 = n ∧ z ≠ 0)⟩

theorem turn_eq (s : StandardFlag m d) (r : K) :
    turn s r = reflect (m + 1) (turnParity s r) := by
  classical
  by_cases h : Turned s r <;> ext i <;>
    simp [turn, turnParity, reflect, h, swapLast, Signed.identity]

theorem reflect_inverse (n : ℕ) (z : ZMod 2) : (reflect n z).inverse = reflect n z := rfl

theorem cancel (a : Signed n) (z : ZMod 2) : (a.comp (reflect n z)).comp (reflect n z) = a := by
  ext i <;> simp [Signed.comp, reflect]

theorem sandwich (a : Signed n) (z w : ZMod 2) :
    (reflect n w).comp (((reflect n w).comp (a.comp (reflect n z))).comp (reflect n z)) = a := by
  ext i <;> simp [Signed.comp, reflect]

theorem parity_reflect (m : ℕ) (z : ZMod 2) :
    ((reflect (m + 1) z).flips.card : ZMod 2) = z := by
  rw [flips_parity, Finset.sum_eq_single (Fin.last m)]
  · simp [reflect]
    exact (show ∀ x : ZMod 2, (if x = 0 then 0 else 1) = x by decide) z
  · intro i _ hi
    have h : i.val ≠ m := fun e => hi (Fin.ext e)
    simp [reflect, h]
  · simp

theorem reflect_positive (z : ZMod 2) {x : Lattice n} (hx : x ∈ positive .even n) :
    (reflect n z).act x ∈ positive .even n := by
  have pair (i j : Fin n) (hij : i < j) :
      (reflect n z).act (axis i - axis j) ∈ positive .even n ∧
      (reflect n z).act (axis i + axis j) ∈ positive .even n := by
    have hi : i.val + 1 ≠ n := by omega
    have h₁ : axis i - axis j ∈ positive .even n :=
      Coroot.positive_iff.mpr (.inl ⟨i, j, hij, rfl⟩)
    have h₂ : axis i + axis j ∈ positive .even n :=
      Coroot.positive_iff.mpr (.inr (.inl ⟨by decide, i, j, hij, rfl⟩))
    rw [sub_eq_add_neg] at h₁
    by_cases h : j.val + 1 = n ∧ z ≠ 0 <;>
      simp [Coroot.act_axis, reflect, hi, h, sub_eq_add_neg, h₂, h₁]
  rcases Coroot.positive_iff.mp hx with ⟨i, j, h, rfl⟩ | ⟨_, i, j, h, rfl⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · exact (pair i j h).1
  · exact (pair i j h).2
  · cases e
  · cases e

theorem pos_image {k : Kind} {a : Signed n} {L M : Levi k n}
    (h : ∀ x ∈ L.pos, a.act x ∈ M.pos) (h' : ∀ x ∈ M.pos, a.inverse.act x ∈ L.pos) :
    L.pos.image a.act = M.pos := by
  refine Finset.Subset.antisymm (Finset.image_subset_iff.mpr h) ?_
  exact fun x hx => Finset.mem_image.mpr ⟨_, h' x hx, a.act_inverse_act x⟩

theorem relative_inverse {k : Kind} {a : Signed n} {L M : Levi k n} (h : L.Relative M a) :
    M.Relative L a.inverse := by
  refine ⟨Signed.valid_inverse h.1, fun x => ?_, ?_⟩
  · apply Coroot.act_injective a
    rw [h.2.1, a.act_inverse_act, a.act_inverse_act]
  · rw [← h.2.2, Finset.image_image]
    simp [Function.comp_def, Signed.inverse_act_act]

theorem reflect_maps {L M : Levi .even n} {z : ZMod 2}
    (h : (reflect n z).act L.level = M.level) (x : Lattice n) (hx : x ∈ L.pos) :
    (reflect n z).act x ∈ M.pos := by
  obtain ⟨hx, h₀⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨reflect_positive z hx, by
    rw [← h, Signed.dotProduct_act, h₀]⟩

open Classical in
/-- The type D level in block coordinates, before choosing the orientation of a wing. -/
def plain (d : Fˣ) (c : Cuts n) : Levi .even n where
  level := (BC.level .sp c).level
  galois := if IsSquare d.val then Signed.identity n else swapLast n
  extended := false

theorem galois_iff (d : Fˣ) (c e : Cuts (m + 1)) (a : Signed (m + 1)) :
    (∀ x, a.act ((plain d c).galois.act x) = (plain d e).galois.act (a.act x)) ↔
      (¬ IsSquare d.val → a.perm (Fin.last m) = Fin.last m) := by
  classical
  by_cases h : IsSquare d.val
  · simp [plain, h, Signed.act_identity]
  simp only [plain, h, ↓reduceIte, not_false_eq_true, true_implies]
  constructor
  · intro ha
    by_contra hne
    have hn : (a.perm (Fin.last m)).val ≠ m := fun he => hne (Fin.ext he)
    have H := congrFun (ha (fun _ => 1)) (a.perm (Fin.last m))
    cases hf : a.flip (Fin.last m) <;> simp [Signed.act, swapLast, hn, hf] at H
  · intro ha x
    ext j
    obtain ⟨i, rfl⟩ := a.perm.surjective j
    have he : (a.perm i).val = m ↔ i.val = m := by
      change (a.perm i).val = (Fin.last m).val ↔ i.val = (Fin.last m).val
      rw [← Fin.ext_iff, ← Fin.ext_iff, ← ha, a.perm.injective.eq_iff, ha]
    cases hf : a.flip i <;> simp [Signed.act, swapLast, he, hf]
    split <;> simp

theorem reflect_relative {c : Cuts (m + 1)} (d : Fˣ) {z : ZMod 2}
    (hz : z ≠ 0 → c.last < m + 1) : (plain d c).Relative (plain d c) (reflect (m + 1) z) := by
  have h : (reflect (m + 1) z).act (plain d c).level = (plain d c).level := by
    ext i
    simp only [Signed.act, reflect, Equiv.refl_symm, Equiv.refl_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, decide_eq_true_eq]
    split
    · next hi =>
      have := hz hi.2
      have hi₀ : (plain d c).level i = 0 := residual .sp c i (by omega)
      rw [hi₀, neg_zero]
    · rfl
  exact ⟨(fun e => nomatch e), (galois_iff d c c (reflect (m + 1) z)).mpr (fun _ => rfl),
    pos_image (reflect_maps h) (reflect_maps h)⟩

theorem level_count (c : Cuts n) (i : Fin n) :
    (BC.level .sp c).level i = (c.ends.card : ℤ) - (c.ends.filter (· ≤ i.val)).card := by
  rcases lt_or_ge i.val c.last with hi | hi
  · change -SplitBC.cutLabel .sp c (SplitBC.row .sp i) = _
    rw [SplitBC.cutLabel, ite_eq_left (show (SplitBC.row .sp i).val < c.last from hi), neg_sub]
    rfl
  · rw [residual .sp c i hi, Finset.filter_eq_self.mpr (fun j hj =>
      (SplitBC.LeviBlocks.end_le_last c hj).trans hi), sub_self]

theorem finish_level (c : Cuts m) (i : Fin (m + 1)) :
    (BC.level .sp c.finish).level i = (BC.level .sp c.widen).level i + 1 := by
  have hn : m + 1 ∉ c.ends := fun h => Nat.not_succ_le_self _ (c.bounds _ h).2
  rw [level_count, level_count]
  simp only [Cuts.finish, Cuts.widen, Finset.filter_insert, ite_eq_right i.isLt.not_ge,
    Finset.card_insert_of_notMem hn]
  omega

/-- A final split singleton changes all levels by one. No sum of distinct
axes is orthogonal to either level. -/
theorem finish_pos (d : Fˣ) (c : Cuts m) (hl : c.last = m) :
    (plain d c.widen).pos = (plain d c.finish).pos := by
  ext x
  rw [Levi.pos, Levi.pos, Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right fun hx => ?_
  simp only [plain]
  rcases Coroot.positive_iff.mp hx with ⟨i, j, h, rfl⟩ | ⟨_, i, j, h, rfl⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · simp only [sub_dotProduct, axis, single_dotProduct, one_mul, finish_level]
    omega
  · have hi := nonneg .sp c.widen i
    have hj := nonneg .sp c.widen j
    have hn : (BC.level .sp c.widen).level i ≠ 0 := by
      rw [Ne, zero_iff, Cuts.last_widen, hl]
      omega
    simp only [add_dotProduct, axis, single_dotProduct, one_mul, finish_level]
    omega
  · cases e
  · cases e

theorem cells_pos (s : StandardFlag m d) :
    (plain d (cells s)).pos = (plain d (chartCuts s)).pos := by
  classical
  cases hw : s.wing with
  | some w => simp [cells, chartCuts, hw]
  | none =>
    by_cases h : IsSquare d.val ∧ s.cuts.last = m
    · simpa [cells, chartCuts, hw, h] using finish_pos d s.cuts h.2
    · simp [cells, chartCuts, hw, h]

theorem nonsquare_last (s : StandardFlag m d) (h : ¬ IsSquare d.val) :
    (chartCuts s).last ≤ m := by
  have hw : s.wing = none := by
    cases s.wing with
    | none => rfl
    | some w => exact (h ⟨w.val, by rw [← pow_two, w.property]⟩).elim
  simpa [chartCuts, h, hw, Cuts.last_widen] using SplitBC.last_le s.cuts

theorem singleton_nonsquare (s : StandardFlag m d) (h : (chartCuts s).last = m) :
    ¬ IsSquare d.val := by
  classical
  intro hsq
  unfold chartCuts at h
  split at h
  · rw [Cuts.last_finish] at h
    omega
  · next hh => exact hh (.inr ⟨hsq, h⟩)

theorem turn_level (s : StandardFlag m d) (r : K) :
    (reflect (m + 1) (turnParity s r)).act (plain d (cells s)).level = (level s r).level := by
  classical
  ext i
  by_cases h : Turned s r <;> by_cases hi : i.val = m <;>
    simp [Signed.act, reflect, plain, turnParity, level, BC.level, h, hi]

theorem turn_relative (s : StandardFlag m d) (r : K) :
    (plain d (chartCuts s)).Relative (level s r) (turn s r) := by
  rw [turn_eq]
  have h := turn_level s r
  have h' := congrArg (reflect (m + 1) (turnParity s r)).inverse.act h
  rw [Signed.inverse_act_act, reflect_inverse] at h'
  refine ⟨(fun e => nomatch e), ?_, ?_⟩
  · exact (galois_iff d (chartCuts s) (cells s) (reflect _ _)).mpr (fun _ => rfl)
  · rw [← cells_pos]
    exact pos_image (reflect_maps h) (reflect_maps h'.symm)

theorem relative_iff (a : Signed (m + 1)) : (level s r).Relative (level t r) a ↔
    (plain d (chartCuts s)).Relative (plain d (chartCuts t))
      ((turn t r).comp (a.comp (turn s r))) := by
  have hs := turn_relative s r
  have ht := turn_relative t r
  rw [turn_eq] at hs ht
  rw [turn_eq, turn_eq]
  constructor
  · exact fun h => (hs.comp h).comp (relative_inverse ht)
  · intro h
    have H := ((relative_inverse hs).comp h).comp ht
    rwa [reflect_inverse, sandwich] at H

section Residual

variable {c e : Cuts n} {a : Signed n}

/-- Both the sum and the difference are Levi coroots for residual axes.
Their heights after transport force the first sign to be positive. -/
theorem pair (ha : (plain d c).Relative (plain d e) a) {i j : Fin n} (hij : i < j)
    (hi : c.last ≤ i.val) :
    e.last ≤ (a.perm i).val ∧ e.last ≤ (a.perm j).val ∧ a.flip i = false := by
  have hi₀ : (plain d c).level i = 0 := residual .sp c i hi
  have hj₀ : (plain d c).level j = 0 := residual .sp c j (by omega)
  have hd : axis i - axis j ∈ (plain d c).pos :=
    Finset.mem_filter.mpr ⟨Coroot.positive_iff.mpr (.inl ⟨i, j, hij, rfl⟩), by
      simp only [axis, sub_dotProduct, single_dotProduct, one_mul, hi₀, hj₀, sub_self]⟩
  have hs : axis i + axis j ∈ (plain d c).pos :=
    Finset.mem_filter.mpr ⟨Coroot.positive_iff.mpr (.inr (.inl ⟨by decide, i, j, hij, rfl⟩)), by
      simp only [axis, add_dotProduct, single_dotProduct, one_mul, hi₀, hj₀, add_zero]⟩
  obtain ⟨hdp, hdl⟩ := Finset.mem_filter.mp (ha.act_mem_pos_iff.mpr hd)
  obtain ⟨hsp, hsl⟩ := Finset.mem_filter.mp (ha.act_mem_pos_iff.mpr hs)
  have hp := Coroot.height_pos hdp
  have hq := Coroot.height_pos hsp
  rw [← zero_iff .sp, ← zero_iff .sp]
  rw [map_sub, Coroot.act_axis, Coroot.act_axis] at hdl hp
  rw [map_add, Coroot.act_axis, Coroot.act_axis] at hsl hq
  cases fi : a.flip i <;> cases fj : a.flip j <;>
    simp [fi, fj, axis, plain, sub_dotProduct, add_dotProduct, neg_dotProduct,
      single_dotProduct] at hdl hsl hp hq ⊢ <;> omega

/-- The additional positive coroots in type C are precisely the single residual axes. -/
theorem bc_pos (d : Fˣ) (c : Cuts n) (x : Lattice n) :
    x ∈ (BC.level .sp c).pos ↔ x ∈ (plain d c).pos ∨
      ∃ i : Fin n, c.last ≤ i.val ∧ axis i = x := by
  rw [Levi.pos, Levi.pos, Finset.mem_filter, Finset.mem_filter]
  change (x ∈ positive .even n ∪ Finset.univ.image axis ∧
    dotProduct x (BC.level .sp c).level = 0) ↔ _
  rw [Finset.mem_union, or_and_right]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨hx, hz⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨i, (zero_iff .sp c i).mp ?_, rfl⟩
    simpa [axis, single_dotProduct] using hz
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      by simp [axis, single_dotProduct, residual .sp c i hi]⟩

/-- Type C transport restricts to the pair coroots because a signed
permutation takes a pair coroot to a pair coroot up to sign. -/
theorem maps_of_bc (d : Fˣ) (ha : (BC.level .sp c).Relative (BC.level .sp e) a)
    (x : Lattice n) (hx : x ∈ (plain d c).pos) : a.act x ∈ (plain d e).pos := by
  have h := ha.act_mem_pos_iff.mpr ((bc_pos d c x).mpr (.inl hx))
  obtain ⟨hp, hz⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨?_, hz⟩
  rcases Coroot.act_sign (k := .even) (a := a) (fun h => nomatch h)
      (Finset.mem_filter.mp hx).1 with h | h
  · exact h
  · exact (Coroot.neg_not_pos hp (Finset.mem_union_left _ h)).elim

end Residual

variable {a : Signed (m + 1)}

theorem residual_image (ha : (plain d (chartCuts s)).Relative (plain d (chartCuts t)) a)
    (i : Fin (m + 1)) (hi : (chartCuts s).last ≤ i.val) :
    (chartCuts t).last ≤ (a.perm i).val ∧ (i.val ≠ m → a.flip i = false) := by
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with h | h
  · have hh := pair ha (j := Fin.last m) h hi
    exact ⟨hh.1, fun _ => hh.2.2⟩
  · have he : i = Fin.last m := Fin.ext h
    refine ⟨?_, fun hn => (hn h).elim⟩
    rcases lt_or_eq_of_le (hi.trans h.le) with hl | hl
    · let j : Fin (m + 1) := ⟨(chartCuts s).last, by omega⟩
      exact (pair ha (i := j) (j := i) (show (chartCuts s).last < i.val by omega) le_rfl).2.1
    · have hn := singleton_nonsquare s hl
      rw [he, (galois_iff d _ _ a).mp ha.2.1 hn]
      exact nonsquare_last t hn

theorem bc_maps (ha : (plain d (chartCuts s)).Relative (plain d (chartCuts t)) a)
    (hf : ∀ i : Fin (m + 1), (chartCuts s).last ≤ i.val → a.flip i = false) :
    BC.Transport.Maps .sp (chartCuts s) (chartCuts t) a := by
  intro x hx
  rw [bc_pos d] at hx ⊢
  rcases hx with hx | ⟨i, hi, rfl⟩
  · exact .inl (ha.act_mem_pos_iff.mpr hx)
  · exact .inr ⟨a.perm i, (residual_image ha i hi).1, by simp [Coroot.act_axis, hf i hi]⟩

theorem bc_of_positive (ha : (plain d (chartCuts s)).Relative (plain d (chartCuts t)) a)
    (hf : ∀ i : Fin (m + 1), (chartCuts s).last ≤ i.val → a.flip i = false) :
    (BC.level .sp (chartCuts s)).Relative (BC.level .sp (chartCuts t)) a := by
  refine BC.Transport.relative_iff.mpr ⟨bc_maps ha hf, bc_maps (relative_inverse ha) ?_⟩
  exact fun i hi => hf _ (residual_image (relative_inverse ha) i hi).1

def residualSign (c : Cuts (m + 1)) (a : Signed (m + 1)) : ZMod 2 :=
  if c.last < m + 1 ∧ a.flip (Fin.last m) then 1 else 0

theorem sign_ne (c : Cuts (m + 1)) (a : Signed (m + 1)) :
    residualSign c a ≠ 0 ↔ c.last < m + 1 ∧ a.flip (Fin.last m) := by
  simp [residualSign]

theorem normalize (ha : (plain d (chartCuts s)).Relative (plain d (chartCuts t)) a) :
    (BC.level .sp (chartCuts s)).Relative (BC.level .sp (chartCuts t))
      (a.comp (reflect (m + 1) (residualSign (chartCuts s) a))) := by
  have hz := (sign_ne (chartCuts s) a).mp
  refine bc_of_positive ((reflect_relative d (fun h => (hz h).1)).comp ha) ?_
  intro i hi
  by_cases h : i.val = m
  · have hi' : (chartCuts s).last < m + 1 := by omega
    rw [show i = Fin.last m from Fin.ext h]
    simp [Signed.comp, reflect, sign_ne, hi']
  · simp [Signed.comp, reflect, h, (residual_image ha i hi).2 h]

theorem of_bc {B : BlockMap (chartCuts s) (chartCuts t)} (h : BC.Corresponds B a) :
    (plain d (chartCuts s)).Relative (plain d (chartCuts t)) a := by
  have ha := h.relative .sp
  refine ⟨(fun e => nomatch e), (galois_iff d _ _ a).mpr ?_,
    pos_image (maps_of_bc d ha) (maps_of_bc d (relative_inverse ha))⟩
  exact fun hn => (h.2.2 (Fin.last m) (nonsquare_last s hn)).1

section Blocks

variable {c e : Cuts n} {B : BlockMap c e} {z : ZMod 2} {u : Signed n}

/-- Removing the admissible residual bit gives the type C correspondence. -/
theorem corresponds_iff (hz : z ≠ 0 → c.last < n) :
    Corresponds B z u ↔ BC.Corresponds B (u.comp (reflect n z)) := by
  have hm : B.Matches (u.comp (reflect n z)) ↔ B.Matches u := by
    have he (j : e.ends) (i : Fin n) (hl : c.start (B.perm j) ≤ i.val)
        (hr : i.val < (B.perm j).val) : (u.comp (reflect n z)).flip i = u.flip i := by
      have hi := Inside.lt_last (c := c) (k := B.perm j) (i := i) ⟨hl, hr⟩
      have hn : ¬ (i.val + 1 = n ∧ z ≠ 0) := by
        rintro ⟨hlast, h⟩
        have := hz h
        omega
      change (decide (i.val + 1 = n ∧ z ≠ 0) ^^ u.flip i) = u.flip i
      rw [decide_eq_false hn, Bool.false_xor]
    constructor
    · intro h j i hl hr
      have hh := h j i hl hr
      rw [he j i hl hr] at hh
      exact hh
    · intro h j i hl hr
      rw [he j i hl hr]
      exact h j i hl hr
  have hf (i : Fin n) : (u.comp (reflect n z)).flip i = false ↔
      (u.flip i = true ↔ i.val + 1 = n ∧ z ≠ 0) := by
    cases h : u.flip i <;> simp [Signed.comp, reflect, h]
  rw [Corresponds, BC.Corresponds, hm]
  simp only [and_iff_right hz, hf]
  rfl

/-- Count each block's contribution to the flip parity by its source interval. -/
theorem block_parity_of_bc (h : BC.Corresponds B u) : (u.flips.card : ZMod 2) = B.parity := by
  let I (j : e.ends) := span n (c.start (B.perm j)) (B.perm j).val
  have mem (j : e.ends) (i : Fin n) : i ∈ I j ↔ Inside c (B.perm j) i := mem_span
  rw [flips_parity]
  calc
    _ = ∑ i : Fin n, ∑ j : e.ends, if i ∈ I j then B.sign j else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases BC.Coordinates.cases_axis B i with ⟨j, hj⟩ | hi
      · rw [Finset.sum_eq_single j]
        · simp only [ite_eq_left ((mem j i).mpr hj), (h.2.1 j i hj.1 hj.2).2]
          exact (show ∀ x : ZMod 2, (if x ≠ 0 then 1 else 0) = x by decide) (B.sign j)
        · intro l _ hl
          exact ite_eq_right fun hi => hl (B.perm.injective (((mem l i).mp hi).unique hj))
        · simp
      · have hn (j : e.ends) : i ∉ I j := fun hj => ((mem j i).mp hj).lt_last.not_ge hi
        simp [hn, (h.2.2 i hi).2]
    _ = B.parity := by
      rw [Finset.sum_comm, BlockMap.parity]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc : (I j).card = e.width j :=
        (card_span _ (c.bounds _ (B.perm j).property).2).trans (B.size j)
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, hc, nsmul_eq_mul, mul_comm]

end Blocks

section SignedBlocks

variable {c e : Cuts (m + 1)} {B : BlockMap c e} {z : ZMod 2}

theorem sign_eq (h : Corresponds B z a) : z = residualSign c a := by
  apply (show ∀ x y : ZMod 2, (x ≠ 0 ↔ y ≠ 0) → x = y by decide)
  rw [sign_ne]
  constructor
  · intro hz
    have hi := h.2.1 hz
    exact ⟨hi, (h.2.2.2 (Fin.last m) (Nat.le_of_lt_succ hi)).2.mpr ⟨rfl, hz⟩⟩
  · rintro ⟨hi, hf⟩
    exact ((h.2.2.2 (Fin.last m) (Nat.le_of_lt_succ hi)).2.mp hf).2

theorem exists_unique_block (ha : (plain d (chartCuts s)).Relative (plain d (chartCuts t)) a) :
    ∃! p : BlockMap (chartCuts s) (chartCuts t) × ZMod 2, Corresponds p.1 p.2 a := by
  obtain ⟨D, hD, huniq⟩ := (BC.rangeStatement .sp _ _ _).1 _ (normalize ha)
  have hz : residualSign (chartCuts s) a ≠ 0 → (chartCuts s).last < m + 1 :=
    fun h => ((sign_ne _ _).mp h).1
  refine ⟨⟨D, residualSign _ a⟩, (corresponds_iff hz).mpr hD, ?_⟩
  rintro ⟨C, w⟩ (hc : Corresponds C w a)
  have he := sign_eq hc
  subst w
  exact Prod.ext (huniq _ ((corresponds_iff hz).mp hc)) rfl

theorem exists_unique_signed (B : BlockMap c e) (hz : z ≠ 0 → c.last < m + 1) :
    ∃! a : Signed (m + 1), Corresponds B z a := by
  obtain ⟨u, hu, huniq⟩ := (BC.rangeStatement .sp _ c e).2.1 B
  refine ⟨u.comp (reflect _ z), (corresponds_iff hz).mpr (by rwa [cancel]), ?_⟩
  intro a ha
  rw [← huniq _ ((corresponds_iff hz).mp ha), cancel]

theorem parity (h : Corresponds B z a) : (a.flips.card : ZMod 2) = B.parity + z := by
  have hb := block_parity_of_bc ((corresponds_iff h.2.1).mp h)
  rw [← cancel a z, flips_comp_parity, hb, parity_reflect]

theorem relative {B : BlockMap (chartCuts s) (chartCuts t)} (h : Corresponds B z a) :
    (plain d (chartCuts s)).Relative (plain d (chartCuts t)) a := by
  have hb := of_bc ((corresponds_iff h.2.1).mp h)
  rw [← cancel a z]
  exact (reflect_relative d h.2.1).comp hb

end SignedBlocks

end Chart

open Chart

/-- The type D relative action in block coordinates, including both components. -/
theorem rangeStatement : RangeStatement := by
  intro F _ _ K _ _ _ m d r _ s t
  let f (a : Signed (m + 1)) := (turn t r).comp (a.comp (turn s r))
  have hinv (a : Signed (m + 1)) : f (f a) = a := by
    simp only [f, turn_eq, sandwich]
  refine ⟨fun a ha => exists_unique_block ((relative_iff a).mp ha), ?_, ?_⟩
  · intro B z _ hz
    obtain ⟨u, hu, huniq⟩ := exists_unique_signed B hz
    refine ⟨f u, show Corresponds B z (f (f u)) by rwa [hinv], ?_⟩
    intro a ha
    rw [← huniq (f a) ha, hinv]
  · intro B z a ha
    refine ⟨(relative_iff a).mpr (relative ha), ?_⟩
    have h : (a.flips.card : ZMod 2) = B.parity + z + turnParity s r + turnParity t r := by
      calc
        _ = ((f (f a)).flips.card : ZMod 2) := by rw [hinv]
        _ = _ := by
          change (((turn t r).comp ((f a).comp (turn s r))).flips.card : ZMod 2) = _
          rw [flips_comp_parity, flips_comp_parity, show ((f a).flips.card : ZMod 2) = _ from
            Chart.parity ha, turn_eq, turn_eq, parity_reflect, parity_reflect, add_comm]
    rw [← ZMod.natCast_eq_zero_iff_even, h]

end Langlands.Endoscopy.ClassicalTits.Even
