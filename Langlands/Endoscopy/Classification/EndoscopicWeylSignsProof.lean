import Langlands.Endoscopy.Classification.EndoscopicWeylSigns

/-! # Signed enumeration of ordered block splittings -/

namespace Langlands.Endoscopy.Classification.EndoscopicWeyl
open Finset

/-- A merge step takes the next block on the left, on the right, or on both sides. -/
def merges : List ℕ → List ℕ → Finset (List (ℕ × ℕ))
  | [], [] => {[]}
  | x :: b, [] => (merges b []).image (List.cons (x, 0))
  | [], y :: c => (merges [] c).image (List.cons (0, y))
  | x :: b, y :: c =>
      (merges b (y :: c)).image (List.cons (x, 0)) ∪
      (merges (x :: b) c).image (List.cons (0, y)) ∪
      (merges b c).image (List.cons (x, y))
termination_by b c => b.length + c.length

private theorem head_disjoint {p q : ℕ × ℕ} (hne : p ≠ q)
    (s t : Finset (List (ℕ × ℕ))) :
    Disjoint (s.image (List.cons p)) (t.image (List.cons q)) := by
  rw [disjoint_left]
  intro L h k
  obtain ⟨l, _, rfl⟩ := mem_image.mp h
  obtain ⟨m, _, he⟩ := mem_image.mp k
  exact hne (List.cons.inj he).1.symm

private theorem sum_head (p : ℕ × ℕ) (s : Finset (List (ℕ × ℕ))) :
    ∑ L ∈ s.image (List.cons p), (-1 : ℂ) ^ L.length =
      -∑ L ∈ s, (-1 : ℂ) ^ L.length := by
  rw [sum_image List.cons_injective.injOn]
  simp [pow_succ]

/-- The signed count of all merges depends only on the two lengths. -/
theorem sum_merges {b c : List ℕ} (hb : ∀ k ∈ b, 0 < k) (hc : ∀ k ∈ c, 0 < k) :
    ∑ L ∈ merges b c, (-1 : ℂ) ^ L.length = (-1 : ℂ) ^ (b.length + c.length) := by
  induction b, c using merges.induct with
  | case1 => simp [merges]
  | case2 x b ih =>
    rw [merges, sum_head, ih (fun _ hk => hb _ (List.mem_cons_of_mem _ hk)) hc]
    simp [pow_succ]
  | case3 y c ih =>
    rw [merges, sum_head, ih hb (fun _ hk => hc _ (List.mem_cons_of_mem _ hk))]
    simp [pow_succ]
  | case4 x b y c ih₁ ih₂ ih₃ =>
    have hx := (hb x List.mem_cons_self).ne'
    have hy := (hc y List.mem_cons_self).ne'
    have hb' : ∀ k ∈ b, 0 < k := fun _ hk => hb _ (List.mem_cons_of_mem _ hk)
    have hc' : ∀ k ∈ c, 0 < k := fun _ hk => hc _ (List.mem_cons_of_mem _ hk)
    have h₁ : (x, 0) ≠ (0, y) := fun h => hx (congrArg Prod.fst h)
    have h₂ : (x, 0) ≠ (x, y) := fun h => hy (congrArg Prod.snd h.symm)
    have h₃ : (0, y) ≠ (x, y) := fun h => hx (congrArg Prod.fst h.symm)
    rw [merges, sum_union (disjoint_union_left.mpr ⟨head_disjoint h₂ _ _, head_disjoint h₃ _ _⟩),
      sum_union (head_disjoint h₁ _ _), sum_head, sum_head, sum_head,
      ih₁ hb' hc, ih₂ hb hc', ih₃ hb' hc']
    simp [Nat.succ_add, pow_succ]

/-- Recover the ambient list from the label. -/
def blocks (L : List (ℕ × ℕ)) : List ℕ := L.map fun p => p.1 + p.2

theorem mem_splits {a : List ℕ} {L : List (ℕ × ℕ)} :
    L ∈ splits a ↔ blocks L = a := by
  induction a generalizing L with
  | nil => cases L <;> simp [splits, blocks]
  | cons k a ih =>
    rw [splits]
    constructor
    · intro h
      obtain ⟨x, hx, hl⟩ := mem_biUnion.mp h
      obtain ⟨l, hm, rfl⟩ := mem_image.mp hl
      exact congrArg₂ List.cons (Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hx)))
        (ih.mp hm)
    · rintro h
      match L with
      | [] => contradiction
      | (x, y) :: l =>
        change (x + y) :: blocks l = k :: a at h
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact mem_biUnion.mpr ⟨x, mem_range.mpr (by omega), mem_image.mpr
          ⟨l, ih.mpr rfl, by simp⟩⟩

theorem blocks_sum (L : List (ℕ × ℕ)) :
    (blocks L).sum = (L.map Prod.fst).sum + (L.map Prod.snd).sum := by
  induction L with
  | nil => rfl
  | cons p l ih => simp only [blocks, List.map_cons, List.sum_cons] at ih ⊢; omega

private theorem target_cons (x y : ℕ) (l : List (ℕ × ℕ)) :
    target ((x, y) :: l) =
      (if x = 0 then (target l).1 else x :: (target l).1,
       if y = 0 then (target l).2 else y :: (target l).2) := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [target, hx, hy]

theorem merges_spec {b c : List ℕ} (hb : ∀ k ∈ b, 0 < k) (hc : ∀ k ∈ c, 0 < k)
    {L : List (ℕ × ℕ)} (h : L ∈ merges b c) :
    (∀ k ∈ blocks L, 0 < k) ∧ target L = (b, c) := by
  induction b, c using merges.induct generalizing L with
  | case1 =>
    simp [merges] at h
    simp [h, blocks, target]
  | case2 x b ih =>
    rw [merges] at h
    obtain ⟨l, hl, rfl⟩ := mem_image.mp h
    have hx := hb x List.mem_cons_self
    obtain ⟨hp, ht⟩ := ih (fun _ hk => hb _ (List.mem_cons_of_mem _ hk)) hc hl
    exact ⟨by simpa [blocks] using And.intro hx hp, by simp [target_cons, hx.ne', ht]⟩
  | case3 y c ih =>
    rw [merges] at h
    obtain ⟨l, hl, rfl⟩ := mem_image.mp h
    have hy := hc y List.mem_cons_self
    obtain ⟨hp, ht⟩ := ih hb (fun _ hk => hc _ (List.mem_cons_of_mem _ hk)) hl
    exact ⟨by simpa [blocks] using And.intro hy hp, by simp [target_cons, hy.ne', ht]⟩
  | case4 x b y c ih₁ ih₂ ih₃ =>
    have hx := hb x List.mem_cons_self
    have hy := hc y List.mem_cons_self
    have hb' : ∀ k ∈ b, 0 < k := fun _ hk => hb _ (List.mem_cons_of_mem _ hk)
    have hc' : ∀ k ∈ c, 0 < k := fun _ hk => hc _ (List.mem_cons_of_mem _ hk)
    simp only [merges, mem_union, mem_image] at h
    rcases h with (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) | ⟨l, hl, rfl⟩
    · obtain ⟨hp, ht⟩ := ih₁ hb' hc hl
      exact ⟨by simpa [blocks] using And.intro hx hp, by simp [target_cons, hx.ne', ht]⟩
    · obtain ⟨hp, ht⟩ := ih₂ hb hc' hl
      exact ⟨by simpa [blocks] using And.intro hy hp, by simp [target_cons, hy.ne', ht]⟩
    · obtain ⟨hp, ht⟩ := ih₃ hb' hc' hl
      refine ⟨?_, by simp [target_cons, hx.ne', hy.ne', ht]⟩
      change ∀ k ∈ (x + y) :: blocks l, 0 < k
      exact List.forall_mem_cons.mpr ⟨by omega, hp⟩

theorem mem_merges_target {L : List (ℕ × ℕ)} (hp : ∀ k ∈ blocks L, 0 < k) :
    L ∈ merges (target L).1 (target L).2 := by
  induction L with
  | nil => simp [target, merges]
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    change ∀ k ∈ (x + y) :: blocks l, 0 < k at hp
    obtain ⟨hxy, hl⟩ := List.forall_mem_cons.mp hp
    specialize ih hl
    rw [target_cons]
    by_cases hx : x = 0
    · subst x
      have hy : y ≠ 0 := by omega
      simp only [hy, ↓reduceIte]
      cases he : (target l).1 <;> rw [he] at ih <;> simp [merges, ih]
    · by_cases hy : y = 0
      · subst y
        simp only [hx, ↓reduceIte]
        cases he : (target l).2 <;> rw [he] at ih <;> simp [merges, ih]
      · simp [hx, hy, merges, ih]

theorem blocks_mem {r rp rn : ℕ} (hr : rp + rn ≤ r) {b : Parabolic rp}
    {c : Parabolic rn} {L : List (ℕ × ℕ)} (hl : L ∈ merges b.val c.val) :
    blocks L ∈ levis r ∧ L ∈ weyl rp rn (blocks L) ∧ target L = (b.val, c.val) := by
  obtain ⟨hb, hb'⟩ := mem_levis.mp b.property
  obtain ⟨hc, hc'⟩ := mem_levis.mp c.property
  obtain ⟨hp, ht⟩ := merges_spec hb hc hl
  have h₁ : (L.map Prod.fst).sum ≤ rp := by
    rw [← sum_nonzero]
    change (target L).1.sum ≤ rp
    rw [ht]
    exact hb'
  have h₂ : (L.map Prod.snd).sum ≤ rn := by
    rw [← sum_nonzero]
    change (target L).2.sum ≤ rn
    rw [ht]
    exact hc'
  refine ⟨mem_levis.mpr ⟨hp, ?_⟩, mem_filter.mpr ⟨mem_splits.mpr rfl, h₁, h₂⟩, ht⟩
  rw [blocks_sum]
  exact (Nat.add_le_add h₁ h₂).trans hr

open scoped Classical in
/-- Reindex one fibre of an arbitrary row system as a single finite sum. -/
theorem row_sum {P Q : Type} [Fintype P] (R : LeviSubdivision.Rows.{0,0,0} P Q) (j : Q) :
    ∑ i : P, (-1 : ℂ) ^ R.ambient i *
      ((univ.filter fun z => R.target i z = j).card : ℂ) =
      ∑ z ∈ univ.sigma (fun i => univ.filter fun w => R.target i w = j),
        (-1 : ℂ) ^ R.ambient z.1 := by
  rw [sum_sigma]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [sum_const, nsmul_eq_mul, mul_comm]

open scoped Classical in
theorem row_mem {P Q : Type} [Fintype P] (R : LeviSubdivision.Rows.{0,0,0} P Q) (j : Q)
    (z : Σ i, R.Weyl i) :
    z ∈ univ.sigma (fun i => univ.filter fun w => R.target i w = j) ↔
      R.target z.1 z.2 = j := by
  simp

theorem row_blocks {r rp rn : ℕ} (a : Parabolic r) (w : (rows r rp rn).Weyl a) :
    blocks w.val = a.val :=
  mem_splits.mp (mem_filter.mp w.property).1

theorem row_target {r rp rn : ℕ} {a : Parabolic r} {w : (rows r rp rn).Weyl a}
    {j : Parabolic rp × Parabolic rn} :
    (rows r rp rn).target a w = j ↔ target w.val = (j.1.val, j.2.val) := by
  rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff, Prod.ext_iff]
  rfl

/-- Each label in the fibre determines its unique ambient row by adding the
two parts block by block. -/
theorem signStatement : SignStatement := by
  intro r rp rn hr j
  rw [row_sum]
  change _ = (-1 : ℂ) ^ (j.1.val.length + j.2.val.length)
  rw [← sum_merges (mem_levis.mp j.1.property).1 (mem_levis.mp j.2.property).1]
  apply sum_bij (fun z _ => z.2.val)
  · rintro ⟨a, w⟩ hz
    have ht := row_target.mp ((row_mem _ _ _).mp hz)
    have hp := (mem_levis.mp a.property).1
    rw [← row_blocks (rp := rp) (rn := rn) a w] at hp
    have hm := mem_merges_target hp
    rw [ht] at hm
    exact hm
  · rintro ⟨a, w⟩ _ ⟨a', w'⟩ _ hw
    have ha : a = a' := Subtype.ext ((row_blocks a w).symm.trans
      ((congrArg blocks hw).trans (row_blocks a' w')))
    subst a'
    exact congrArg (Sigma.mk a) (Subtype.ext hw)
  · intro L hl
    obtain ⟨ha, hw, ht⟩ := blocks_mem hr hl
    exact ⟨⟨⟨blocks L, ha⟩, ⟨L, hw⟩⟩, (row_mem _ _ _).mpr (row_target.mpr ht), rfl⟩
  · rintro ⟨a, w⟩ _
    change (-1 : ℂ) ^ a.val.length = (-1 : ℂ) ^ w.val.length
    exact congrArg (fun n => (-1 : ℂ) ^ n)
      ((congrArg List.length (row_blocks a w).symm).trans (List.length_map _))

end Langlands.Endoscopy.Classification.EndoscopicWeyl
