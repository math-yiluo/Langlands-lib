import Langlands.Representation.Archimedean.RealLanglandsDominanceBound
import Langlands.Representation.Archimedean.RealLanglandsDominanceCombinatorics

/-!
# Weighted sums over the blocks of a standard parabolic subgroup

For block sizes `sz : Fin c → ℕ` the class `cls sz p` of a position `p` is the number of blocks
ending at or before `p` (`cls_val_eq_card`), so a sum `∑_p cls(p) f(p)` is a sum of tail sums
of `f` (`sum_cls_mul`). This gives:

* `scaleExponent_re_flat`: for `es = flat dss` the exponent `scaleExponent` computed from the
  real parts of the position exponents of `es` equals the one computed from its block
  exponents, because the two differ by `±|w|/2` on the two positions of an induction block
  (`expDev`), which cancel over every initial segment of whole blocks (`sum_expDev_append`);
* `sum_cls_pad`: inserting `M` empty classes after the class `j` (`pad`) adds `M` times the tail
  sum of `f` from the end of class `j`;
* `exists_eq_sz`: two decompositions of positions into nonempty classes on which a function `t`
  is constant and across which it strictly decreases have the same class sizes.
-/

noncomputable section

open Finset

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.LocalFactor.Archimedean RealInducedStandardBound RealLeviChart RealLeviSlices
  RealTieClasses GramFormula

namespace RealLanglandsDominance

/-! ## The class of a position as a count -/

section Count

variable {c : ℕ} (sz : Fin c → ℕ)

theorem start_succ_eq (i : Fin c) : start sz ((i : ℕ) + 1) = start sz i + sz i := by
  rw [start, start, Finset.sum_range_succ]
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]

theorem start_cls_le (p : Fin (∑ i, sz i)) :
    start sz (cls sz p) ≤ p ∧ (p : ℕ) < start sz (cls sz p) + sz (cls sz p) := by
  obtain ⟨a, ha⟩ := pos_cls sz p
  have hp : (p : ℕ) = start sz (cls sz p) + a := by rw [← val_pos, ha]
  have := a.2
  omega

/-- The blocks before the class of `p` are those ending at or before `p`. -/
theorem lt_cls_iff (p : Fin (∑ i, sz i)) (i : Fin c) :
    i < cls sz p ↔ start sz ((i : ℕ) + 1) ≤ p := by
  obtain ⟨h1, h2⟩ := start_cls_le sz p
  rw [start_succ_eq]
  constructor
  · intro h
    have h3 := start_succ_le sz (Fin.lt_def.mp h) i.2
    have e : sz ⟨(i : ℕ), i.2⟩ = sz i := rfl
    rw [e] at h3
    omega
  · intro h
    by_contra hcon
    have hle : (cls sz p : ℕ) < (i : ℕ) + 1 := by
      have := not_lt.mp hcon
      rw [Fin.le_def] at this
      omega
    have h3 := start_succ_le sz hle (cls sz p).2
    have e : sz ⟨((cls sz p : Fin c) : ℕ), (cls sz p).2⟩ = sz (cls sz p) := rfl
    rw [e, start_succ_eq] at h3
    omega

/-- **The class of a position** is the number of blocks ending at or before it. -/
theorem cls_val_eq_card (p : Fin (∑ i, sz i)) :
    (cls sz p : ℕ) = (univ.filter fun i : Fin c => start sz ((i : ℕ) + 1) ≤ p).card := by
  have : (univ.filter fun i : Fin c => start sz ((i : ℕ) + 1) ≤ p) = Iio (cls sz p) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_Iio, lt_cls_iff]
  rw [this, Fin.card_Iio]

theorem sum_fin_ite_le (f : ℕ → ℝ) (N m : ℕ) :
    ∑ p : Fin N, (((if m ≤ (p : ℕ) then 1 else 0 : ℕ) : ℝ)) * f p = ∑ l ∈ Ico m N, f l := by
  have h1 : Ico m N = (range N).filter (fun l => m ≤ l) := by
    ext l
    simp only [mem_Ico, mem_filter, mem_range]
    omega
  rw [h1, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range (fun l => if m ≤ l then f l else 0)]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

/-- **Weighted sums as sums of tail sums.** `∑_p cls(p) f(p) = ∑_i ∑_{start(i+1) ≤ l < N} f(l)`. -/
theorem sum_cls_mul (f : ℕ → ℝ) :
    ∑ p : Fin (∑ i, sz i), ((cls sz p : ℕ) : ℝ) * f p =
      ∑ i : Fin c, ∑ l ∈ Ico (start sz ((i : ℕ) + 1)) (∑ i, sz i), f l := by
  calc ∑ p : Fin (∑ i, sz i), ((cls sz p : ℕ) : ℝ) * f p
      = ∑ p : Fin (∑ i, sz i), ∑ i : Fin c,
          (((if start sz ((i : ℕ) + 1) ≤ (p : ℕ) then 1 else 0 : ℕ) : ℝ)) * f p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [cls_val_eq_card, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => sum_fin_ite_le f _ _

theorem start_le_sum (k : ℕ) : start sz k ≤ ∑ i, sz i := by
  have e : start sz c = ∑ i, sz i := by
    rw [start, ← Fin.sum_univ_eq_sum_range (fun i => if h : i < c then sz ⟨i, h⟩ else 0) c]
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [← e, start, start]
  rcases le_total k c with hk | hk
  · exact Finset.sum_le_sum_of_subset (range_subset_range.mpr hk)
  · rw [← Finset.sum_range_add_sum_Ico _ hk]
    have : ∑ i ∈ Ico c k, (if h : i < c then sz ⟨i, h⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have := (mem_Ico.mp hi).1
        simp only [show ¬ i < c by omega, ↓reduceDIte]
    rw [this, add_zero]

end Count

/-! ## Real parts of position exponents -/

section Deviation

/-- The real part of the position exponent minus the block exponent: `±|w|/2` on the two
positions of an induction block of weight `w`, and `0` elsewhere. -/
def expDev (ds : List RealBlock) (l : ℕ) : ℝ :=
  (realPositionExponent ds l).re - realPositionBlockExponent ds l

/-- The deviations cancel over every initial segment of whole blocks. -/
theorem sum_expDev_append : ∀ (A B : List RealBlock),
    ∑ l ∈ range (realRank A), expDev (A ++ B) l = 0
  | [], _ => by simp [realRank_nil]
  | .character d :: A, B => by
      have h := sum_expDev_append A B
      rw [realRank_cons, show RealBlock.rank (.character d) + realRank A = realRank A + 1 by
        simp only [RealBlock.rank]; omega, Finset.sum_range_succ']
      simp only [expDev, List.cons_append, realPositionExponent, realPositionBlockExponent]
        at h ⊢
      rw [h, sub_self, add_zero]
  | .induced d :: A, B => by
      have h := sum_expDev_append A B
      rw [realRank_cons, show RealBlock.rank (.induced d) + realRank A = realRank A + 1 + 1 by
        simp only [RealBlock.rank]; omega, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [expDev, List.cons_append, realPositionExponent, realPositionBlockExponent,
        zero_add] at h ⊢
      rw [h]
      simp only [Complex.add_re, Complex.sub_re]
      ring

theorem sum_expDev_eq_zero (ds : List RealBlock) :
    ∑ l ∈ range (realRank ds), expDev ds l = 0 := by
  simpa using sum_expDev_append ds []

variable {c : ℕ}

theorem realRank_flatten_take (dss : Fin c → List RealBlock) :
    ∀ m : ℕ, m ≤ c → realRank ((List.ofFn dss).take m).flatten = start (sz dss) m
  | 0, _ => by simp [realRank_nil, start_zero']
  | m + 1, hm => by
      rw [List.take_add_one, List.flatten_append, RealLeviSlices.realRank_append,
        realRank_flatten_take dss m (by omega), start, start, Finset.sum_range_succ,
        dite_eq_left (by omega : m < c)]
      congr 1
      simp [sz, show m < c by omega]

/-- The end of every class is the rank of an initial segment of whole blocks. -/
theorem exists_flat_eq_append (dss : Fin c → List RealBlock) (i : Fin c) :
    ∃ A B : List RealBlock, flat dss = A ++ B ∧ realRank A = start (sz dss) ((i : ℕ) + 1) :=
  ⟨((List.ofFn dss).take ((i : ℕ) + 1)).flatten, ((List.ofFn dss).drop ((i : ℕ) + 1)).flatten,
    by rw [← List.flatten_append, List.take_append_drop]; rfl,
    realRank_flatten_take dss _ i.2⟩

theorem sum_cls_mul_expDev (dss : Fin c → List RealBlock) :
    ∑ p : Fin (∑ i, sz dss i), ((cls (sz dss) p : ℕ) : ℝ) * expDev (flat dss) p = 0 := by
  rw [sum_cls_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨A, B, hAB, hA⟩ := exists_flat_eq_append dss i
  have hle := start_le_sum (sz dss) ((i : ℕ) + 1)
  have htot := sum_expDev_eq_zero (flat dss)
  rw [realRank_flat] at htot
  rw [← Finset.sum_range_add_sum_Ico _ hle] at htot
  have hpre : ∑ l ∈ range (start (sz dss) ((i : ℕ) + 1)), expDev (flat dss) l = 0 := by
    rw [← hA, hAB]
    exact sum_expDev_append A B
  rw [hpre, zero_add] at htot
  exact htot

/-- For `es = flat dss`, the exponent `scaleExponent` from the real parts of the position
exponents equals the one from the block exponents. -/
theorem scaleExponent_re_flat (dss : Fin c → List RealBlock) :
    scaleExponent (sz dss) (fun l => (realPositionExponent (flat dss) l).re) =
      scaleExponent (sz dss) (realPositionBlockExponent (flat dss)) := by
  have h := sum_cls_mul_expDev dss
  unfold scaleExponent
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← neg_eq_zero, ← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [expDev]
  ring

end Deviation

/-! ## Inserting empty classes -/

section Pad

variable {c : ℕ}

/-- The classes, extended by empty lists beyond `c`. -/
def ext (dss : Fin c → List RealBlock) (k : ℕ) : List RealBlock :=
  if h : k < c then dss ⟨k, h⟩ else []

/-- The classes with `M` empty classes inserted after the class `j`, indexed by `ℕ`. -/
def padN (dss : Fin c → List RealBlock) (j M k : ℕ) : List RealBlock :=
  if k ≤ j then ext dss k else if k ≤ j + M then [] else ext dss (k - M)

/-- The classes with `M` empty classes inserted after the class `j`. -/
def pad (dss : Fin c → List RealBlock) (j M : ℕ) : Fin (c + M) → List RealBlock :=
  fun i => padN dss j M i

theorem start_eq_sum {c' : ℕ} (dss : Fin c' → List RealBlock) (g : ℕ → List RealBlock)
    (hg : ∀ (i : ℕ) (h : i < c'), g i = dss ⟨i, h⟩) (hg' : ∀ i, c' ≤ i → g i = []) (k : ℕ) :
    start (sz dss) k = ∑ i ∈ range k, realRank (g i) := by
  rw [start]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [hg i h]
    rfl
  · rw [hg' i (not_lt.mp h), realRank_nil]

theorem start_eq_sum_ext (dss : Fin c → List RealBlock) (k : ℕ) :
    start (sz dss) k = ∑ i ∈ range k, realRank (ext dss i) :=
  start_eq_sum dss (ext dss) (fun _ h => dite_eq_left h)
    (fun _ h => dite_eq_right (not_lt.mpr h)) k

theorem start_pad {j : ℕ} (hj : j < c) (dss : Fin c → List RealBlock) (M k : ℕ) :
    start (sz (pad dss j M)) k = ∑ i ∈ range k, realRank (padN dss j M i) :=
  start_eq_sum (pad dss j M) (padN dss j M) (fun i h => rfl) (fun i h => by
    rw [padN, ite_eq_right (by omega), ite_eq_right (by omega), ext, dite_eq_right (by omega)]) k

/-- The ends of the classes after the insertion, expressed through the original ones. -/
theorem sum_padN {j : ℕ} (dss : Fin c → List RealBlock) (M : ℕ) :
    ∀ k : ℕ, ∑ i ∈ range k, realRank (padN dss j M i) =
      ∑ i ∈ range (if k ≤ j + 1 then k else if k ≤ j + 1 + M then j + 1 else k - M),
        realRank (ext dss i)
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, sum_padN dss M k]
      by_cases h1 : k ≤ j
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), padN, ite_eq_left h1, Finset.sum_range_succ]
      · by_cases h2 : k ≤ j + M
        · rw [padN, ite_eq_right h1, ite_eq_left h2, realRank_nil, add_zero, ite_eq_right (by omega : ¬ k + 1 ≤ j + 1),
            ite_eq_left (by omega : k + 1 ≤ j + 1 + M)]
          by_cases h3 : k ≤ j + 1
          · rw [ite_eq_left h3, show k = j + 1 by omega]
          · rw [ite_eq_right h3, ite_eq_left (by omega)]
        · rw [padN, ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega : ¬ k + 1 ≤ j + 1),
            ite_eq_right (by omega : ¬ k + 1 ≤ j + 1 + M), show k + 1 - M = (k - M) + 1 by omega,
            Finset.sum_range_succ]
          by_cases h3 : k ≤ j + 1
          · rw [ite_eq_left h3, show k - M = k by omega]
          · by_cases h4 : k ≤ j + 1 + M
            · rw [ite_eq_right h3, ite_eq_left h4, show k - M = j + 1 by omega]
            · rw [ite_eq_right h3, ite_eq_right h4]

theorem sum_sz_pad {j : ℕ} (hj : j < c) (dss : Fin c → List RealBlock) (M : ℕ) :
    ∑ i, sz (pad dss j M) i = ∑ i, sz dss i := by
  have h1 := start_le_sum (sz (pad dss j M)) (c + M)
  have e1 : start (sz (pad dss j M)) (c + M) = ∑ i, sz (pad dss j M) i := by
    rw [start, ← Fin.sum_univ_eq_sum_range (fun i => if h : i < c + M then
      sz (pad dss j M) ⟨i, h⟩ else 0) (c + M)]
    exact Finset.sum_congr rfl fun i _ => by simp
  have e2 : start (sz dss) c = ∑ i, sz dss i := by
    rw [start, ← Fin.sum_univ_eq_sum_range (fun i => if h : i < c then
      sz dss ⟨i, h⟩ else 0) c]
    exact Finset.sum_congr rfl fun i _ => by simp
  have hidx : (if c + M ≤ j + 1 then c + M else if c + M ≤ j + 1 + M then j + 1 else c + M - M)
      = c := by
    split_ifs <;> omega
  rw [← e1, ← e2, start_pad hj, sum_padN, hidx, ← start_eq_sum_ext]

/-- **Weighted sums after the insertion.** -/
theorem sum_cls_pad {j : ℕ} (hj : j < c) (dss : Fin c → List RealBlock) (M : ℕ) (f : ℕ → ℝ) :
    ∑ p : Fin (∑ i, sz (pad dss j M) i), ((cls (sz (pad dss j M)) p : ℕ) : ℝ) * f p =
      ∑ p : Fin (∑ i, sz dss i), ((cls (sz dss) p : ℕ) : ℝ) * f p +
        M * ∑ l ∈ Ico (start (sz dss) (j + 1)) (∑ i, sz dss i), f l := by
  rw [sum_cls_mul, sum_cls_mul, sum_sz_pad hj]
  set N := ∑ i, sz dss i
  set T : ℕ → ℝ := fun m => ∑ l ∈ Ico m N, f l with hT
  set S : ℕ → ℕ := fun k => start (sz dss) k with hS
  have hP : ∀ i : ℕ, start (sz (pad dss j M)) (i + 1) =
      S (if i + 1 ≤ j + 1 then i + 1 else if i + 1 ≤ j + 1 + M then j + 1 else i + 1 - M) := by
    intro i
    rw [start_pad hj, sum_padN, hS]
    simp only
    rw [start_eq_sum_ext]
  change ∑ i : Fin (c + M), T (start (sz (pad dss j M)) ((i : ℕ) + 1)) =
    ∑ i : Fin c, T (S ((i : ℕ) + 1)) + M * T (S (j + 1))
  rw [Fin.sum_univ_eq_sum_range (fun i => T (start (sz (pad dss j M)) (i + 1))),
    Fin.sum_univ_eq_sum_range (fun i => T (S (i + 1)))]
  simp only [hP]
  rw [← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ c + M by omega),
    ← Finset.sum_Ico_consecutive _ (show j + 1 ≤ j + 1 + M by omega) (show j + 1 + M ≤ c + M by omega),
    ← Finset.sum_range_add_sum_Ico (fun i => T (S (i + 1))) (show j + 1 ≤ c by omega)]
  have e1 : ∑ i ∈ range (j + 1), T (S (if i + 1 ≤ j + 1 then i + 1 else
      if i + 1 ≤ j + 1 + M then j + 1 else i + 1 - M)) = ∑ i ∈ range (j + 1), T (S (i + 1)) :=
    Finset.sum_congr rfl fun i hi => by
      rw [ite_eq_left (by have := mem_range.mp hi; omega)]
  have e2 : ∑ i ∈ Ico (j + 1) (j + 1 + M), T (S (if i + 1 ≤ j + 1 then i + 1 else
      if i + 1 ≤ j + 1 + M then j + 1 else i + 1 - M)) = M * T (S (j + 1)) := by
    rw [Finset.sum_congr rfl fun i hi => by
      have := mem_Ico.mp hi
      rw [ite_eq_right (by omega), ite_eq_left (by omega)], Finset.sum_const, Nat.card_Ico,
      Nat.add_sub_cancel_left, nsmul_eq_mul]
  have e3 : ∑ i ∈ Ico (j + 1 + M) (c + M), T (S (if i + 1 ≤ j + 1 then i + 1 else
      if i + 1 ≤ j + 1 + M then j + 1 else i + 1 - M)) = ∑ i ∈ Ico (j + 1) c, T (S (i + 1)) := by
    rw [Finset.sum_congr rfl fun i hi => by
      have := mem_Ico.mp hi
      rw [ite_eq_right (by omega), ite_eq_right (by omega), show i + 1 - M = (i - M) + 1 by omega]]
    rw [← Finset.sum_Ico_add' (fun i => T (S (i - M + 1))) (j + 1) c M]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.add_sub_cancel]
  rw [e1, e2, e3]
  ring

theorem mem_padN {dss : Fin c → List RealBlock} {j M k : ℕ} {x : RealBlock}
    (hx : x ∈ padN dss j M k) :
    (k ≤ j ∧ ∃ h : k < c, x ∈ dss ⟨k, h⟩) ∨ (j + M < k ∧ ∃ h : k - M < c, x ∈ dss ⟨k - M, h⟩) := by
  unfold padN ext at hx
  split_ifs at hx with h1 h2 h3 h4
  · exact Or.inl ⟨h1, h2, hx⟩
  · simp at hx
  · simp at hx
  · exact Or.inr ⟨by omega, h4, hx⟩
  · simp at hx

theorem flat_pad {j : ℕ} (hj : j < c) (dss : Fin c → List RealBlock) (M : ℕ) :
    flat (pad dss j M) = flat dss := by
  have hL : List.ofFn (pad dss j M) = (List.ofFn dss).take (j + 1) ++
      List.replicate M [] ++ (List.ofFn dss).drop (j + 1) := by
    have hm : min (j + 1) c = j + 1 := by omega
    refine List.ext_getElem (by simp; omega) fun k h1 h2 => ?_
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_take,
      List.length_ofFn, List.length_replicate, List.getElem_take, List.getElem_replicate,
      List.getElem_drop, pad, padN, ext, hm]
    split_ifs <;> first | rfl | omega | (congr 1; ext; simp only; omega)
  rw [flat, hL, flat, List.flatten_append, List.flatten_append, List.flatten_replicate_nil,
    List.append_nil, ← List.flatten_append, List.take_append_drop]

/-- The inserted classes keep the tie conditions. -/
theorem tie_pad {j : ℕ} {dss : Fin c → List RealBlock}
    (heq : ∀ i, ∀ x ∈ dss i, ∀ y ∈ dss i, realBlockExponent x = realBlockExponent y)
    (hlt : ∀ i j : Fin c, i < j → ∀ x ∈ dss i, ∀ y ∈ dss j,
      realBlockExponent y < realBlockExponent x) (M : ℕ) :
    (∀ i, ∀ x ∈ pad dss j M i, ∀ y ∈ pad dss j M i, realBlockExponent x = realBlockExponent y) ∧
      (∀ i i' : Fin (c + M), i < i' → ∀ x ∈ pad dss j M i, ∀ y ∈ pad dss j M i',
        realBlockExponent y < realBlockExponent x) := by
  constructor
  · intro i x hx y hy
    rcases mem_padN hx with ⟨h1, h2, hx'⟩ | ⟨h1, h2, hx'⟩ <;>
      rcases mem_padN hy with ⟨h3, h4, hy'⟩ | ⟨h3, h4, hy'⟩
    · exact heq _ x hx' y hy'
    · omega
    · omega
    · exact heq _ x hx' y hy'
  · intro i i' hii' x hx y hy
    have hlt' : (i : ℕ) < i' := hii'
    rcases mem_padN hx with ⟨h1, h2, hx'⟩ | ⟨h1, h2, hx'⟩ <;>
      rcases mem_padN hy with ⟨h3, h4, hy'⟩ | ⟨h3, h4, hy'⟩
    · exact hlt _ _ (Fin.lt_def.mpr (by simp; omega)) x hx' y hy'
    · exact hlt _ _ (Fin.lt_def.mpr (by simp; omega)) x hx' y hy'
    · omega
    · exact hlt _ _ (Fin.lt_def.mpr (by simp; omega)) x hx' y hy'

end Pad

/-! ## Uniqueness of the tie classes -/

section Unique

variable {c : ℕ} (sz : Fin c → ℕ)

/-- The size of a block is the number of positions in it. -/
theorem card_cls_eq (i : Fin c) :
    (univ.filter fun p : Fin (∑ i, sz i) => cls sz p = i).card = sz i := by
  have : (univ.filter fun p : Fin (∑ i, sz i) => cls sz p = i) = univ.image (pos sz i) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro rfl
      obtain ⟨a, ha⟩ := pos_cls sz p
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      exact cls_pos sz i a
  rw [this, card_image_of_injective _ (fun a b h => by
    have := congrArg (fun p => (finSigmaFinEquiv.symm p)) h
    simp only [pos, Equiv.symm_apply_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
    exact this), card_univ, Fintype.card_fin]

variable {sz} {n : ℕ} (hn : ∑ i, sz i = n) {t : ℕ → ℝ}
  (hne : ∀ i, 0 < sz i)
  (hconst : ∀ p q : Fin (∑ i, sz i), cls sz p = cls sz q → t p = t q)
  (hstrict : ∀ p q : Fin (∑ i, sz i), cls sz p < cls sz q → t q < t p)
include hn hne hconst hstrict

/-- The value of `t` on a class. -/
def classValue (t : ℕ → ℝ) (hne : ∀ i, 0 < sz i) (i : Fin c) : ℝ := t (pos sz i ⟨0, hne i⟩)

omit hn hstrict in
theorem classValue_cls (p : Fin (∑ i, sz i)) : classValue t hne (cls sz p) = t p :=
  hconst _ _ (cls_pos sz _ _)

omit hn hconst in
theorem classValue_strictAnti : StrictAnti (classValue t hne) := by
  intro i i' h
  have := hstrict (pos sz i ⟨0, hne i⟩) (pos sz i' ⟨0, hne i'⟩) (by rw [cls_pos, cls_pos]; exact h)
  exact this

omit hstrict in
theorem image_eq : (range n).image t = univ.image (classValue t hne) := by
  subst hn
  ext v
  simp only [mem_image, mem_range, mem_univ, true_and]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨cls sz ⟨l, hl⟩, classValue_cls hne hconst ⟨l, hl⟩⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, (pos sz i ⟨0, hne i⟩).2, rfl⟩

theorem card_image_eq : ((range n).image t).card = c := by
  rw [image_eq hn hne hconst,
    card_image_of_injective _ (classValue_strictAnti hne hstrict).injective, card_univ,
    Fintype.card_fin]

/-- **The class of a position** is the number of values of `t` larger than its value. -/
theorem cls_eq_card_gt (p : Fin (∑ i, sz i)) :
    (cls sz p : ℕ) = (((range n).image t).filter fun v => t p < v).card := by
  have hinj := (classValue_strictAnti hne hstrict).injective
  have : (((range n).image t).filter fun v => t p < v) =
      (Iio (cls sz p)).image (classValue t hne) := by
    rw [image_eq hn hne hconst]
    ext v
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_Iio]
    constructor
    · rintro ⟨⟨i, rfl⟩, hv⟩
      refine ⟨i, ?_, rfl⟩
      rw [← classValue_cls hne hconst p] at hv
      exact (classValue_strictAnti hne hstrict).lt_iff_gt.mp hv
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      rw [← classValue_cls hne hconst p]
      exact classValue_strictAnti hne hstrict hi
  rw [this, card_image_of_injective _ hinj, Fin.card_Iio]

/-- The size of a class, through the values of `t`. -/
theorem sz_eq_card (i : Fin c) :
    sz i = ((range n).filter fun l =>
      (((range n).image t).filter fun v => t l < v).card = i).card := by
  rw [← card_cls_eq sz i]
  subst hn
  rw [Finset.card_filter, Finset.card_filter,
    ← Fin.sum_univ_eq_sum_range (fun l => if (((range (∑ i, sz i)).image t).filter
      fun v => t l < v).card = (i : ℕ) then 1 else 0)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← cls_eq_card_gt rfl hne hconst hstrict p]
  simp only [Fin.val_inj]

end Unique

/-- **Uniqueness of the tie classes.** Two decompositions of the positions below `n` into
nonempty classes, on each of which `t` is constant and across which `t` strictly decreases, have
the same number of classes and the same class sizes. -/
theorem exists_eq_sz {c₁ c₂ n : ℕ} {sz₁ : Fin c₁ → ℕ} {sz₂ : Fin c₂ → ℕ} {t₁ t₂ : ℕ → ℝ}
    (hn₁ : ∑ i, sz₁ i = n) (hn₂ : ∑ i, sz₂ i = n) (ht : ∀ l < n, t₁ l = t₂ l)
    (hne₁ : ∀ i, 0 < sz₁ i) (hne₂ : ∀ i, 0 < sz₂ i)
    (hconst₁ : ∀ p q : Fin (∑ i, sz₁ i), cls sz₁ p = cls sz₁ q → t₁ p = t₁ q)
    (hconst₂ : ∀ p q : Fin (∑ i, sz₂ i), cls sz₂ p = cls sz₂ q → t₂ p = t₂ q)
    (hstrict₁ : ∀ p q : Fin (∑ i, sz₁ i), cls sz₁ p < cls sz₁ q → t₁ q < t₁ p)
    (hstrict₂ : ∀ p q : Fin (∑ i, sz₂ i), cls sz₂ p < cls sz₂ q → t₂ q < t₂ p) :
    ∃ h : c₁ = c₂, ∀ i, sz₁ i = sz₂ (Fin.cast h i) := by
  have himg : (range n).image t₁ = (range n).image t₂ :=
    Finset.image_congr fun l hl => ht l (mem_range.mp hl)
  have hc : c₁ = c₂ := by
    rw [← card_image_eq hn₁ hne₁ hconst₁ hstrict₁, ← card_image_eq hn₂ hne₂ hconst₂ hstrict₂,
      himg]
  refine ⟨hc, fun i => ?_⟩
  rw [sz_eq_card hn₁ hne₁ hconst₁ hstrict₁, sz_eq_card hn₂ hne₂ hconst₂ hstrict₂, himg,
    Fin.val_cast]
  exact congrArg Finset.card (Finset.filter_congr fun l hl => by rw [ht l (mem_range.mp hl)])

end RealLanglandsDominance

end Langlands.Archimedean
