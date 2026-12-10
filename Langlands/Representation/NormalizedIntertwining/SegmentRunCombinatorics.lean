import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Building Speh blocks by merges and unlinked exchanges

Combinatorics of the surjectivity argument of Mœglin–Waldspurger, §I.8, Lemma (ii).
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

/-- Segment data: segment `i` has members `j = 0, …, k i` with real exponents `top i - j`;
`t i` is the half-length parameter of its square-integrable block, and `SameLine` records
condition (1) of MW §I.6.3 (equal cuspidal lines). -/
structure SegmentData (m : ℕ) where
  k : Fin m → ℕ
  top : Fin m → ℝ
  t : Fin m → ℝ
  two_t : ∀ i, ∃ n : ℤ, 2 * t i = n
  SameLine : Fin m → Fin m → Prop
  sameLine_symm : ∀ i j, SameLine i j → SameLine j i

namespace SegmentData

variable {m : ℕ} (D : SegmentData m)

/-- An item `(i, lo, hi)`: the members `lo, …, hi` of segment `i`. -/
abbrev Item (m : ℕ) := Fin m × ℕ × ℕ

/-- Lower real end `a` of an item. -/
def lower (x : Item m) : ℝ := D.top x.1 - x.2.2

/-- Upper real end `b` of an item. -/
def upper (x : Item m) : ℝ := D.top x.1 - x.2.1

/-- MW §I.6.3: the triples of two items are linked. -/
def Linked (x y : Item m) : Prop :=
  D.SameLine x.1 y.1 ∧ (∃ z : ℤ, D.lower x - D.lower y - (D.t x.1 - D.t y.1) = z) ∧
    ((D.upper y + |D.t x.1 - D.t y.1| < D.upper x ∧ D.lower y + |D.t x.1 - D.t y.1| < D.lower x ∧
        D.lower x - D.upper y ≤ 1 + D.t x.1 + D.t y.1) ∨
      (D.upper x + |D.t x.1 - D.t y.1| < D.upper y ∧ D.lower x + |D.t x.1 - D.t y.1| < D.lower y ∧
        D.lower y - D.upper x ≤ 1 + D.t x.1 + D.t y.1))

/-- MW §I.6.3: `[a, b]` dominates `[a', b']`. -/
def Dominates (x y : Item m) : Prop :=
  D.upper y < D.upper x ∨ (D.upper x = D.upper y ∧ D.lower y ≤ D.lower x)

theorem linked_symm {x y : Item m} (h : D.Linked x y) : D.Linked y x := by
  obtain ⟨hl, ⟨z, hz⟩, h3⟩ := h
  refine ⟨D.sameLine_symm _ _ hl, ⟨-z, ?_⟩, ?_⟩
  · push_cast; linarith
  · rw [abs_sub_comm]
    rcases h3 with h3 | h3
    · exact Or.inr ⟨h3.1, h3.2.1, by linarith [h3.2.2]⟩
    · exact Or.inl ⟨h3.1, h3.2.1, by linarith [h3.2.2]⟩

/-- Items with the same real interval are not linked. -/
theorem not_linked_of_eq {x y : Item m} (hu : D.upper x = D.upper y)
    (_hl : D.lower x = D.lower y) : ¬ D.Linked x y := by
  rintro ⟨-, -, h3 | h3⟩
  · linarith [h3.1, abs_nonneg (D.t x.1 - D.t y.1)]
  · linarith [h3.1, abs_nonneg (D.t x.1 - D.t y.1)]

/-- The arithmetic of shortening: an integer `n` with `e + δ = n`, `2δ ∈ ℤ`, `0 < e < 1`
forces `|δ| ≥ e`. -/
theorem half_integer_bound {e δ : ℝ} {n p : ℤ} (hn : e + δ = n) (hp : 2 * δ = p) (he0 : 0 < e)
    (he1 : e < 1) : e ≤ |δ| := by
  have h2e : (2 * e : ℝ) = ((2 * n - p : ℤ) : ℝ) := by push_cast; linarith
  have hlo : (0 : ℤ) < 2 * n - p := by exact_mod_cast (show (0 : ℝ) < ((2 * n - p : ℤ) : ℝ) by
    rw [← h2e]; linarith)
  have hhi : 2 * n - p < (2 : ℤ) := by exact_mod_cast (show ((2 * n - p : ℤ) : ℝ) < 2 by
    rw [← h2e]; linarith)
  have h1 : 2 * n - p = 1 := by omega
  have he : e = 1 / 2 := by
    have : (2 * e : ℝ) = 1 := by rw [h2e, h1]; norm_num
    linarith
  have hδ : δ = n - 1 / 2 := by linarith
  rw [he, hδ]
  rcases le_or_gt (1 : ℤ) n with h | h
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
    rw [abs_of_neg (by linarith)]; linarith

/-- MW, shortening the most dominant segment from the top keeps hypothesis (P). Here `x` is the
most dominant item `[a, b]`, `x'` its shortening `[a, b - 1]` and `y` any other item. -/
theorem shorten_P {x x' y : Item m} (hx1 : x'.1 = x.1) (hxu : D.upper x' = D.upper x - 1)
    (hxl : D.lower x' = D.lower x) (hxlen : ∃ q : ℤ, D.upper x - D.lower x = q)
    (hylen : ∃ q : ℤ, D.upper y - D.lower y = q)
    (hmax : D.upper y ≤ D.upper x) (hmax' : D.upper y = D.upper x → D.lower y ≤ D.lower x) :
    ¬ D.Linked x' y ∨ D.Dominates x' y := by
  by_cases hdom : D.Dominates x' y
  · exact Or.inr hdom
  left
  rintro ⟨-, ⟨z, hz⟩, h3⟩
  simp only [Dominates, not_or, not_and, not_le, not_lt] at hdom
  obtain ⟨hd1, hd2⟩ := hdom
  have habs := abs_nonneg (D.t x'.1 - D.t y.1)
  rcases h3 with h3 | h3
  · linarith [h3.1]
  · obtain ⟨h31, h32, -⟩ := h3
    rcases eq_or_lt_of_le hmax with hb | hb
    · linarith [hmax' hb]
    obtain ⟨qx, hqx⟩ := hxlen
    obtain ⟨qy, hqy⟩ := hylen
    obtain ⟨px, hpx⟩ := D.two_t x.1
    obtain ⟨py, hpy⟩ := D.two_t y.1
    rw [hx1] at hz h31 h32 habs
    have hb' := half_integer_bound (e := D.upper y - D.upper x' ) (δ := D.t x.1 - D.t y.1)
      (n := qy - qx + 1 - z) (p := px - py) (by push_cast; linarith) (by push_cast; linarith)
      (by linarith) (by linarith)
    linarith

/-- The most dominant item is not linked with an item that it equals or is unlinked with. -/
theorem not_linked_of_P {x y : Item m} (hP : ¬ D.Linked y x ∨ D.Dominates y x)
    (hmax : D.upper y ≤ D.upper x) (hmax' : D.upper y = D.upper x → D.lower y ≤ D.lower x) :
    ¬ D.Linked x y := by
  rcases hP with hP | hP
  · exact fun h => hP (D.linked_symm h)
  · rcases hP with hP | ⟨hu, hl⟩
    · linarith
    · exact D.not_linked_of_eq hu.symm (le_antisymm hl (hmax' hu))

/-- A positive real `e` with `e > |δ|`, `e + δ ∈ ℤ` and `2δ ∈ ℤ` is at least `1`. -/
theorem one_le_of_half_integer {e δ : ℝ} {n p : ℤ} (hn : e + δ = n) (hp : 2 * δ = p)
    (he : |δ| < e) : 1 ≤ e := by
  by_contra h
  have h0 : 0 < e := lt_of_le_of_lt (abs_nonneg δ) he
  linarith [half_integer_bound hn hp h0 (lt_of_not_ge h)]

/-- MW §I.10, p. 639: if the center of `x` exceeds the center of `y` minus `1`, then the
triples of `x` and `y` are not linked or `x` dominates `y`. -/
theorem not_linked_or_dominates_of_center {x y : Item m}
    (hxlen : ∃ q : ℤ, D.upper x - D.lower x = q) (hylen : ∃ q : ℤ, D.upper y - D.lower y = q)
    (hc : -1 < (D.upper x + D.lower x) / 2 - (D.upper y + D.lower y) / 2) :
    ¬ D.Linked x y ∨ D.Dominates x y := by
  by_cases hdom : D.Dominates x y
  · exact Or.inr hdom
  left
  rintro ⟨-, ⟨z, hz⟩, h3 | h3⟩
  · exact hdom (Or.inl (by linarith [h3.1, abs_nonneg (D.t x.1 - D.t y.1)]))
  · obtain ⟨h31, h32, -⟩ := h3
    obtain ⟨qx, hqx⟩ := hxlen
    obtain ⟨qy, hqy⟩ := hylen
    obtain ⟨px, hpx⟩ := D.two_t x.1
    obtain ⟨py, hpy⟩ := D.two_t y.1
    have hl := one_le_of_half_integer (e := D.lower y - D.lower x) (δ := D.t x.1 - D.t y.1)
      (n := -z) (p := px - py) (by push_cast; linarith) (by push_cast; linarith) (by linarith)
    have hu := one_le_of_half_integer (e := D.upper y - D.upper x) (δ := D.t x.1 - D.t y.1)
      (n := qy - qx - z) (p := px - py) (by push_cast; linarith) (by push_cast; linarith)
      (by linarith)
    linarith

/-- One step: merge a single member into the next item of the same segment, or exchange two
adjacent unlinked items. -/
inductive Move : List (Item m) → List (Item m) → Prop
  | merge (L R : List (Item m)) (i : Fin m) (lo hi : ℕ) :
      Move (L ++ (i, lo, lo) :: (i, lo + 1, hi) :: R) (L ++ (i, lo, hi) :: R)
  | swap (L R : List (Item m)) (x y : Item m) (h : ¬ D.Linked x y) (hne : x.1 ≠ y.1) :
      Move (L ++ x :: y :: R) (L ++ y :: x :: R)

/-- Reachability by moves. -/
def Reachable : List (Item m) → List (Item m) → Prop := Relation.ReflTransGen D.Move

theorem Move.cons {L L' : List (Item m)} (h : D.Move L L') (x : Item m) :
    D.Move (x :: L) (x :: L') := by
  cases h with
  | merge L R i lo hi => exact Move.merge (x :: L) R i lo hi
  | swap L R a b hab hne => exact Move.swap (x :: L) R a b hab hne

theorem Reachable.cons {L L' : List (Item m)} (h : D.Reachable L L') (x : Item m) :
    D.Reachable (x :: L) (x :: L') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih => exact ih.tail (hm.cons D x)

/-- Move an item to the right past items it is not linked with. -/
theorem reachable_bubble (x : Item m) (A B : List (Item m))
    (h : ∀ y ∈ A, ¬ D.Linked x y ∧ x.1 ≠ y.1) :
    D.Reachable (x :: (A ++ B)) (A ++ x :: B) := by
  induction A with
  | nil => exact Relation.ReflTransGen.refl
  | cons y A ih =>
    have hy := h y List.mem_cons_self
    have h1 : D.Move (x :: (y :: A ++ B)) (y :: x :: (A ++ B)) := by
      have := Move.swap (D := D) [] (A ++ B) x y hy.1 hy.2
      simpa using this
    exact (Relation.ReflTransGen.single h1).trans
      ((ih fun z hz => h z (List.mem_cons_of_mem _ hz)).cons D y)

/-- The item of the remaining members `c i, …, k i` of segment `i`. -/
def full (c : Fin m → ℕ) (i : Fin m) : Item m := (i, c i, D.k i)

/-- A single member `(i, j)` as an item. -/
def singleItem (x : Fin m × ℕ) : Item m := (x.1, x.2, x.2)

/-- The real exponent `top i - j` of the member `(i, j)`. -/
def exponent (x : Fin m × ℕ) : ℝ := D.top x.1 - x.2

/-- Hypothesis (P) of MW §I.8 for an order of the remaining segments. -/
def HypP (c : Fin m → ℕ) (O : List (Fin m)) : Prop :=
  O.Pairwise fun i j => ¬ D.Linked (D.full c i) (D.full c j) ∨ D.Dominates (D.full c i) (D.full c j)

set_option maxHeartbeats 1000000 in
/-- MW §I.8, Lemma (ii), combinatorial core: listing the remaining members by repeatedly
taking the top member of the most dominant segment gives a list with weakly decreasing real
exponents, from which the full items in any order satisfying (P) are reachable by merges and
exchanges of unlinked items. -/
theorem exists_reachable (n : ℕ) : ∀ (c : Fin m → ℕ), (∑ i, (D.k i + 1 - c i) = n) →
    (∀ i, c i ≤ D.k i + 1) → ∀ O : List (Fin m), O.Nodup → (∀ i, i ∈ O ↔ c i ≤ D.k i) →
    D.HypP c O → ∃ S : List (Fin m × ℕ), S.Nodup ∧
      (∀ x, x ∈ S ↔ c x.1 ≤ x.2 ∧ x.2 ≤ D.k x.1) ∧
      S.Pairwise (fun x y => D.exponent y ≤ D.exponent x) ∧
      D.Reachable (S.map singleItem) (O.map (D.full c)) := by
  classical
  induction n with
  | zero =>
    intro c hsum hc O hO hmem hP
    have hall : ∀ i, D.k i + 1 ≤ c i := by
      intro i
      have := (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      omega
    have hO' : O = [] := by
      rcases O with _ | ⟨j, O⟩
      · rfl
      · exfalso
        have h1 := (hmem j).mp List.mem_cons_self
        have h2 := hall j
        omega
    subst hO'
    refine ⟨[], List.nodup_nil, fun x => ?_, List.Pairwise.nil, Relation.ReflTransGen.refl⟩
    simp only [List.not_mem_nil, false_iff, not_and, not_le]
    intro h
    have := hall x.1
    omega
  | succ n ih =>
    intro c hsum hc O hO hmem hP
    have hne : (Finset.univ.filter fun i => c i ≤ D.k i).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have : ∑ i, (D.k i + 1 - c i) = 0 := Finset.sum_eq_zero fun i _ => by
        have := h (Finset.mem_univ i)
        have := hc i
        omega
      omega
    obtain ⟨d₀, hd₀, hmax₀⟩ := Finset.exists_max_image _ (fun i => D.upper (D.full c i)) hne
    let U := Finset.univ.filter fun i => c i ≤ D.k i ∧ D.upper (D.full c i) = D.upper (D.full c d₀)
    have hU : U.Nonempty := ⟨d₀, by simpa [U] using (Finset.mem_filter.mp hd₀).2⟩
    obtain ⟨d, hd, hmaxd⟩ := Finset.exists_max_image U (fun i => D.lower (D.full c i)) hU
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hd hmaxd
    have hmax (j : Fin m) (hj : c j ≤ D.k j) : D.upper (D.full c j) ≤ D.upper (D.full c d) := by
      rw [hd.2]
      exact hmax₀ j (by simp [hj])
    have hmax' (j : Fin m) (hj : c j ≤ D.k j) (h : D.upper (D.full c j) = D.upper (D.full c d)) :
        D.lower (D.full c j) ≤ D.lower (D.full c d) :=
      hmaxd j ⟨hj, h.trans hd.2⟩
    have hdk : c d ≤ D.k d := hd.1
    have hdO : d ∈ O := (hmem d).mpr hdk
    let c' := Function.update c d (c d + 1)
    have hc'd : c' d = c d + 1 := Function.update_self _ _ _
    have hc'ne (j : Fin m) (hj : j ≠ d) : c' j = c j := Function.update_of_ne hj _ _
    have hfull (j : Fin m) (hj : j ≠ d) : D.full c' j = D.full c j := by
      simp only [full, hc'ne j hj]
    -- the remaining count drops by one
    have hsum' : ∑ i, (D.k i + 1 - c' i) = n := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i => D.k i + 1 - c i) (Finset.mem_univ d)
      have h2 := Finset.add_sum_erase Finset.univ (fun i => D.k i + 1 - c' i) (Finset.mem_univ d)
      have h3 : ∑ i ∈ Finset.univ.erase d, (D.k i + 1 - c' i) =
          ∑ i ∈ Finset.univ.erase d, (D.k i + 1 - c i) :=
        Finset.sum_congr rfl fun i hi => by rw [hc'ne i (Finset.ne_of_mem_erase hi)]
      rw [hc'd] at h2
      omega
    have hc' (i : Fin m) : c' i ≤ D.k i + 1 := by
      by_cases hi : i = d
      · subst hi; rw [hc'd]; omega
      · rw [hc'ne i hi]; exact hc i
    let O' := if c d + 1 ≤ D.k d then d :: O.erase d else O.erase d
    have hdE : d ∉ O.erase d := hO.not_mem_erase
    have hO' : O'.Nodup := by
      by_cases h : c d + 1 ≤ D.k d
      · simp only [O', h, ↓reduceIte]
        exact List.nodup_cons.mpr ⟨hdE, hO.erase d⟩
      · simp only [O', h, ↓reduceIte]
        exact hO.erase d
    have hmem' (i : Fin m) : i ∈ O' ↔ c' i ≤ D.k i := by
      by_cases hi : i = d
      · subst hi
        rw [hc'd]
        by_cases h : c i + 1 ≤ D.k i
        · simp only [O', ↓reduceIte, List.mem_cons, true_or, h]
        · simp only [O', ↓reduceIte, hdE, h]
      · rw [hc'ne i hi]
        have : i ∈ O' ↔ i ∈ O.erase d := by
          by_cases h : c d + 1 ≤ D.k d
          · simp only [O', h, ↓reduceIte, List.mem_cons, hi, false_or]
          · simp only [O', h, ↓reduceIte]
        rw [this, List.mem_erase_of_ne hi, hmem]
    have hPerase : (O.erase d).Pairwise fun i j =>
        ¬ D.Linked (D.full c' i) (D.full c' j) ∨ D.Dominates (D.full c' i) (D.full c' j) := by
      have h := hP.sublist (O.erase_sublist (a := d))
      refine h.imp_of_mem fun {i j} hi hj hij => ?_
      have hi' : i ≠ d := fun h => hdE (h ▸ hi)
      have hj' : j ≠ d := fun h => hdE (h ▸ hj)
      rw [hfull i hi', hfull j hj']
      exact hij
    have hP' : D.HypP c' O' := by
      by_cases h : c d + 1 ≤ D.k d
      · simp only [HypP, O', h, ↓reduceIte]
        refine List.Pairwise.cons (fun j hj => ?_) hPerase
        have hj' : j ≠ d := fun h => hdE (h ▸ hj)
        have hjr : c j ≤ D.k j := (hmem j).mp (List.mem_of_mem_erase hj)
        rw [hfull j hj']
        refine D.shorten_P (x := D.full c d) rfl ?_ rfl ?_ ?_ (hmax j hjr) (hmax' j hjr)
        · simp only [upper, full, hc'd]; push_cast; ring
        · exact ⟨(D.k d : ℤ) - c d, by simp only [upper, lower, full]; push_cast; ring⟩
        · exact ⟨(D.k j : ℤ) - c j, by simp only [upper, lower, full]; push_cast; ring⟩
      · simp only [HypP, O', h, ↓reduceIte]
        exact hPerase
    obtain ⟨S', hS'nd, hS'mem, hS'ch, hS'r⟩ := ih c' hsum' hc' O' hO' hmem' hP'
    refine ⟨(d, c d) :: S', ?_, fun x => ?_, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨fun h => ?_, hS'nd⟩
      have := (hS'mem _).mp h
      simp only [hc'd] at this
      omega
    · rw [List.mem_cons, hS'mem]
      obtain ⟨x1, x2⟩ := x
      simp only [Prod.mk.injEq]
      by_cases hx : x1 = d
      · subst hx
        rw [hc'd]
        constructor
        · rintro (⟨-, h⟩ | ⟨h1, h2⟩)
          · subst h; exact ⟨le_rfl, hdk⟩
          · exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          rcases eq_or_lt_of_le h1 with h | h
          · exact Or.inl ⟨rfl, h.symm⟩
          · exact Or.inr ⟨by omega, h2⟩
      · rw [hc'ne _ hx]
        simp only [hx, false_and, false_or]
    · refine List.pairwise_cons.mpr ⟨fun y hyS => ?_, hS'ch⟩
      obtain ⟨hy1, hy2⟩ := (hS'mem y).mp hyS
      have hyr : c y.1 ≤ D.k y.1 := by
        by_cases h : y.1 = d
        · rw [h]; exact hdk
        · rw [hc'ne _ h] at hy1; omega
      have hyc : c y.1 ≤ y.2 := by
        by_cases h : y.1 = d
        · rw [h] at hy1 ⊢; rw [hc'd] at hy1; omega
        · rwa [hc'ne _ h] at hy1
      have h1 := hmax y.1 hyr
      simp only [exponent, upper, full] at h1 ⊢
      have : (c y.1 : ℝ) ≤ y.2 := by exact_mod_cast hyc
      linarith
    · -- reach the full items in order `O`
      have hstep1 : D.Reachable (((d, c d) :: S').map singleItem)
          (singleItem (d, c d) :: O'.map (D.full c')) := by
        rw [List.map_cons]
        exact hS'r.cons D _
      have hErase : (O.erase d).map (D.full c') = (O.erase d).map (D.full c) :=
        List.map_congr_left fun j hj => hfull j fun h => hdE (h ▸ hj)
      have hstep2 : D.Reachable (singleItem (d, c d) :: O'.map (D.full c'))
          (D.full c d :: (O.erase d).map (D.full c)) := by
        by_cases h : c d + 1 ≤ D.k d
        · simp only [O', h, ↓reduceIte, List.map_cons, hErase]
          have hm := Move.merge (D := D) [] ((O.erase d).map (D.full c)) d (c d) (D.k d)
          have e1 : D.full c' d = (d, c d + 1, D.k d) := by simp only [full, hc'd]
          rw [e1]
          exact Relation.ReflTransGen.single (by simpa [singleItem, full] using hm)
        · have hck : c d = D.k d := by omega
          simp only [O', h, ↓reduceIte, hErase]
          have e2 : singleItem (d, c d) = D.full c d := by
            simp only [singleItem, full, hck]
          rw [e2]
          exact Relation.ReflTransGen.refl
      obtain ⟨A, B, hAB⟩ := List.append_of_mem hdO
      have hdA : d ∉ A := by
        intro h
        rw [hAB] at hO
        exact (List.nodup_append.mp hO).2.2 d h d List.mem_cons_self rfl
      have hEr : O.erase d = A ++ B := by
        rw [hAB, List.erase_append_right _ hdA, List.erase_cons_head]
      have hstep3 : D.Reachable (D.full c d :: (O.erase d).map (D.full c)) (O.map (D.full c)) := by
        rw [hEr, List.map_append, hAB, List.map_append, List.map_cons]
        refine D.reachable_bubble _ _ _ fun y hy => ?_
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
        have hPO := hP
        rw [HypP, hAB, List.pairwise_append] at hPO
        have hld := hPO.2.2 l hl d List.mem_cons_self
        have hlr : c l ≤ D.k l := (hmem l).mp (by rw [hAB]; exact List.mem_append_left _ hl)
        refine ⟨D.not_linked_of_P hld (hmax l hlr) (hmax' l hlr), ?_⟩
        intro hdl
        have hdl' : d = l := hdl
        exact hdA (by rw [hdl']; exact hl)
      exact (hstep1.trans hstep2).trans hstep3

end SegmentData

end Langlands.NormalizedIntertwining
