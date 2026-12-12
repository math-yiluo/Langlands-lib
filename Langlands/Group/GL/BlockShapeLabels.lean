import Langlands.Group.GL.ReverseBlocks

/-! # Block shapes from labels of the coordinates

See `BlockShapeLabels.md`.
-/

set_option autoImplicit false

namespace Langlands.GeneralLinear.BlockShape

variable {n : ℕ} (B : BlockShape n)

/-! ### Offsets of the blocks -/

/-- The size of the block with a natural-number label, zero beyond the last block. -/
def runSize (l : ℕ) : ℕ := if h : l < B.length then B.size ⟨l, h⟩ else 0

/-- The first coordinate of the block with a natural-number label: the total size of the
blocks before it. -/
def runOffset (r : ℕ) : ℕ := ∑ l ∈ Finset.range r, B.runSize l

theorem runOffset_zero : B.runOffset 0 = 0 := by
  simp [runOffset]

theorem runOffset_succ (r : ℕ) : B.runOffset (r + 1) = B.runOffset r + B.runSize r :=
  Finset.sum_range_succ _ _

theorem runOffset_mono {r r' : ℕ} (h : r ≤ r') : B.runOffset r ≤ B.runOffset r' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem runOffset_length : B.runOffset B.length = n := by
  rw [runOffset, ← Fin.sum_univ_eq_sum_range]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans B.sum_eq
  rw [runSize, dite_eq_left i.2]

theorem val_indexEquiv_eq (i : Fin B.length) (a : Fin (B.size i)) :
    (B.indexEquiv ⟨i, a⟩ : ℕ) = B.runOffset i + a := by
  change ((finSigmaFinEquiv ⟨i, a⟩ : Fin (∑ j, B.size j)) : ℕ) = _
  rw [finSigmaFinEquiv_apply, runOffset, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [runSize, dite_eq_left (l.2.trans i.2)]
  rfl

theorem le_coordinateBlock_iff_runOffset_le (r : ℕ) (x : Fin n) :
    r ≤ (B.coordinateBlock x : ℕ) ↔ B.runOffset r ≤ x := by
  obtain ⟨⟨l, a⟩, rfl⟩ := B.indexEquiv.surjective x
  have hc : B.coordinateBlock (B.indexEquiv ⟨l, a⟩) = l := by
    simp only [coordinateBlock, Equiv.symm_apply_apply]
  rw [hc, val_indexEquiv_eq]
  constructor
  · intro h
    exact (B.runOffset_mono h).trans (Nat.le_add_right _ _)
  · intro h
    by_contra hlt
    have h1 : B.runOffset (l + 1) ≤ B.runOffset r := B.runOffset_mono (by omega)
    rw [runOffset_succ, runSize, dite_eq_left l.2, Fin.eta] at h1
    have := a.2
    omega

private theorem coordinateBlock_mono_of_runOffset {x y : Fin n} (h : x ≤ y) :
    B.coordinateBlock x ≤ B.coordinateBlock y := by
  rw [Fin.le_def] at h ⊢
  exact (B.le_coordinateBlock_iff_runOffset_le _ y).mpr
    (((B.le_coordinateBlock_iff_runOffset_le _ x).mp le_rfl).trans h)

theorem coordinateBlock_val_eq_zero (x : Fin n) (hx : (x : ℕ) = 0) :
    (B.coordinateBlock x : ℕ) = 0 := by
  by_contra h
  have hL : 0 < B.length := lt_of_le_of_lt (Nat.zero_le _) (B.coordinateBlock x).2
  have h1 := (B.le_coordinateBlock_iff_runOffset_le 1 x).mp (by omega)
  rw [runOffset_succ, runOffset_zero, zero_add, runSize, dite_eq_left hL] at h1
  have := B.positive ⟨0, hL⟩
  omega

theorem coordinateBlock_succ_le (x y : Fin n) (hxy : (y : ℕ) = x + 1) :
    (B.coordinateBlock y : ℕ) ≤ B.coordinateBlock x + 1 := by
  by_contra h
  have h1 := (B.le_coordinateBlock_iff_runOffset_le (B.coordinateBlock x + 1 + 1) y).mp
    (by omega)
  have h2 : ¬ B.runOffset (B.coordinateBlock x + 1) ≤ x := fun h' =>
    absurd ((B.le_coordinateBlock_iff_runOffset_le _ x).mpr h') (by omega)
  have hl : (B.coordinateBlock x : ℕ) + 1 < B.length := by
    have := (B.coordinateBlock y).2
    omega
  rw [runOffset_succ, runSize, dite_eq_left hl] at h1
  have := B.positive ⟨_, hl⟩
  omega

theorem coordinateBlock_surjective : Function.Surjective B.coordinateBlock := fun i =>
  ⟨B.indexEquiv ⟨i, ⟨0, B.positive i⟩⟩, by simp only [coordinateBlock, Equiv.symm_apply_apply]⟩

/-! ### A block shape is determined by which coordinates share a block -/

theorem length_eq_card_image :
    B.length = (Finset.univ.image fun x => (B.coordinateBlock x : ℕ)).card := by
  have h : (Finset.univ.image fun x => (B.coordinateBlock x : ℕ)) =
      (Finset.univ.image B.coordinateBlock).image Fin.val := by
    rw [Finset.image_image]
    rfl
  rw [h, Finset.image_univ_of_surjective B.coordinateBlock_surjective,
    Finset.card_image_of_injective _ Fin.val_injective, Finset.card_univ, Fintype.card_fin]

theorem size_eq_card (i : Fin B.length) :
    B.size i = (Finset.univ.filter fun x => (B.coordinateBlock x : ℕ) = i).card := by
  rw [← Finset.card_fin (B.size i)]
  refine Finset.card_bij (fun a _ => B.indexEquiv ⟨i, a⟩) ?_ ?_ ?_
  · intro a _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [coordinateBlock, Equiv.symm_apply_apply]
  · intro a _ b _ h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (B.indexEquiv.injective h)).2
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨j, a⟩, rfl⟩ := B.indexEquiv.surjective x
    have hj : j = i := by
      apply Fin.ext
      rw [← hx]
      simp only [coordinateBlock, Equiv.symm_apply_apply]
    subst hj
    exact ⟨a, Finset.mem_univ _, rfl⟩

theorem coordinateBlock_val_eq_of_iff {B' : BlockShape n}
    (h : ∀ x y : Fin n, B.coordinateBlock x = B.coordinateBlock y ↔
      B'.coordinateBlock x = B'.coordinateBlock y) (x : Fin n) :
    (B.coordinateBlock x : ℕ) = B'.coordinateBlock x := by
  obtain ⟨m, hm⟩ : ∃ m, (x : ℕ) = m := ⟨_, rfl⟩
  induction m generalizing x with
  | zero => rw [B.coordinateBlock_val_eq_zero x hm, B'.coordinateBlock_val_eq_zero x hm]
  | succ m ih =>
    let x' : Fin n := ⟨m, by omega⟩
    have hx' := ih x' rfl
    have hxy : (x : ℕ) = x' + 1 := hm
    have hle : x' ≤ x := by
      rw [Fin.le_def]
      omega
    have h1 := B.coordinateBlock_succ_le x' x hxy
    have h2 := B'.coordinateBlock_succ_le x' x hxy
    have h3 := B.coordinateBlock_mono_of_runOffset hle
    have h4 := B'.coordinateBlock_mono_of_runOffset hle
    rw [Fin.le_def] at h3 h4
    have h5 := h x' x
    rw [Fin.ext_iff, Fin.ext_iff] at h5
    by_cases hc : (B.coordinateBlock x' : ℕ) = B.coordinateBlock x
    · have := h5.mp hc
      omega
    · have : ¬ (B'.coordinateBlock x' : ℕ) = B'.coordinateBlock x := fun h' => hc (h5.mpr h')
      omega

private theorem ext_of_size' {B₁ B₂ : BlockShape n} (hl : B₁.length = B₂.length)
    (hs : ∀ i, B₁.size i = B₂.size (Fin.cast hl i)) : B₁ = B₂ := by
  rcases B₁ with ⟨l, s₁, p₁, e₁⟩
  rcases B₂ with ⟨l₂, s₂, p₂, e₂⟩
  dsimp only at hl hs
  subst hl
  have hs' : s₁ = s₂ := funext fun i => hs i
  subst hs'
  rfl

/-- Two block shapes of the same rank in which the same pairs of coordinates share a block are
equal. -/
theorem eq_of_coordinateBlock_iff {B' : BlockShape n}
    (h : ∀ x y : Fin n, B.coordinateBlock x = B.coordinateBlock y ↔
      B'.coordinateBlock x = B'.coordinateBlock y) : B = B' := by
  have hv := B.coordinateBlock_val_eq_of_iff h
  have hl : B.length = B'.length := by
    rw [B.length_eq_card_image, B'.length_eq_card_image]
    simp only [hv]
  refine ext_of_size' hl fun i => ?_
  rw [B.size_eq_card, B'.size_eq_card]
  congr 1
  refine Finset.filter_congr fun x _ => ?_
  rw [hv x]
  exact Iff.rfl

/-! ### Reversed shapes -/

theorem runOffset_reverse_add {r : ℕ} (hr : r ≤ B.length) :
    B.reverse.runOffset r + B.runOffset (B.length - r) = n := by
  induction r with
  | zero => rw [runOffset_zero, Nat.sub_zero, zero_add, B.runOffset_length]
  | succ r ih =>
    have ih := ih (by omega)
    have h1 : B.length - r = B.length - (r + 1) + 1 := by omega
    rw [h1, runOffset_succ] at ih
    rw [runOffset_succ]
    have hs : B.reverse.runSize r = B.runSize (B.length - (r + 1)) := by
      have hr' : r < B.reverse.length := by
        rw [reverse_length]
        omega
      rw [runSize, runSize, dite_eq_left hr',
        dite_eq_left (show B.length - (r + 1) < B.length by omega)]
      show B.size (Fin.rev ⟨r, hr'⟩) = _
      congr 1
    omega

theorem coordinateBlock_reverse_add (x : Fin n) :
    (B.reverse.coordinateBlock x : ℕ) + B.coordinateBlock x.rev + 1 = B.length := by
  have key : ∀ r ≤ B.length,
      (B.length - r ≤ (B.coordinateBlock x.rev : ℕ) ↔ (B.reverse.coordinateBlock x : ℕ) < r) := by
    intro r hr
    rw [B.le_coordinateBlock_iff_runOffset_le, Fin.val_rev, ← not_le,
      B.reverse.le_coordinateBlock_iff_runOffset_le]
    have h1 := B.runOffset_reverse_add hr
    have h2 := x.2
    constructor
    · intro h h'
      omega
    · intro h
      omega
  have hlt : (B.reverse.coordinateBlock x : ℕ) < B.length := (B.reverse.coordinateBlock x).2
  have k1 := (key ((B.reverse.coordinateBlock x : ℕ) + 1) (by omega)).mpr (by omega)
  have k2 := mt (key (B.reverse.coordinateBlock x : ℕ) (by omega)).mp (lt_irrefl _)
  omega

theorem coordinateBlock_reverse_eq_iff (x y : Fin n) :
    B.reverse.coordinateBlock x = B.reverse.coordinateBlock y ↔
      B.coordinateBlock x.rev = B.coordinateBlock y.rev := by
  have hx := B.coordinateBlock_reverse_add x
  have hy := B.coordinateBlock_reverse_add y
  rw [Fin.ext_iff, Fin.ext_iff]
  constructor <;> intro h <;> omega

/-! ### The block shape of a labelling by consecutive level sets -/

/-- The number of positions before `a` whose label differs from the next label. -/
def labelBreaks {α : Type*} [DecidableEq α] (f : Fin n → α) (a : ℕ) : ℕ :=
  ∑ z ∈ Finset.range a, if ∀ h : z + 1 < n, f ⟨z, by omega⟩ = f ⟨z + 1, h⟩ then 0 else 1

section Labels

variable {α : Type*} [DecidableEq α] (f : Fin n → α)

theorem labelBreaks_mono {a b : ℕ} (h : a ≤ b) : labelBreaks f a ≤ labelBreaks f b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem labelBreaks_add (a k : ℕ) :
    labelBreaks f (a + k) = labelBreaks f a +
      ∑ z ∈ Finset.Ico a (a + k),
        if ∀ h : z + 1 < n, f ⟨z, by omega⟩ = f ⟨z + 1, h⟩ then 0 else 1 := by
  unfold labelBreaks
  exact (Finset.sum_range_add_sum_Ico _ (Nat.le_add_right a k)).symm

theorem labelBreaks_succ_le (a : ℕ) : labelBreaks f (a + 1) ≤ labelBreaks f a + 1 := by
  simp only [labelBreaks, Finset.sum_range_succ]
  split_ifs <;> omega

theorem exists_labelBreaks_eq (m : ℕ) {l : ℕ} (hl : l ≤ labelBreaks f m) :
    ∃ a ≤ m, labelBreaks f a = l := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    simp only [labelBreaks, Finset.range_zero, Finset.sum_empty] at hl ⊢
    omega
  | succ m ih =>
    by_cases h : l ≤ labelBreaks f m
    · obtain ⟨a, ha, rfl⟩ := ih h
      exact ⟨a, ha.trans (Nat.le_succ m), rfl⟩
    · have := labelBreaks_succ_le f m
      exact ⟨m + 1, le_rfl, by omega⟩

/-- The block shape whose blocks are the maximal runs of consecutive coordinates with equal
labels. -/
def ofLabels : BlockShape n where
  length := if n = 0 then 0 else labelBreaks f (n - 1) + 1
  size l := (Finset.univ.filter fun x : Fin n => labelBreaks f x = l).card
  positive l := by
    have hl := l.2
    have hn : n ≠ 0 := by
      intro h0
      simp [h0] at hl
    replace hl : (l : ℕ) < labelBreaks f (n - 1) + 1 := hl.trans_eq (ite_eq_right hn)
    obtain ⟨a, ha, hal⟩ := exists_labelBreaks_eq f (n - 1) (l := l) (by omega)
    exact Finset.card_pos.mpr ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal⟩⟩
  sum_eq := by
    rw [Fin.sum_univ_eq_sum_range (fun l => (Finset.univ.filter fun x : Fin n =>
      labelBreaks f x = l).card), ← Finset.card_eq_sum_card_fiberwise, Finset.card_univ,
      Fintype.card_fin]
    intro x _
    rw [Finset.mem_coe, Finset.mem_range, ite_eq_right (by have := x.2; omega)]
    have := labelBreaks_mono f (show (x : ℕ) ≤ n - 1 by have := x.2; omega)
    show labelBreaks f x < _
    omega

theorem runOffset_ofLabels (r : ℕ) :
    (ofLabels f).runOffset r =
      (Finset.univ.filter fun x : Fin n => labelBreaks f x < r).card := by
  have hs (l : ℕ) : (ofLabels f).runSize l =
      (Finset.univ.filter fun x : Fin n => labelBreaks f x = l).card := by
    rw [runSize]
    split_ifs with h
    · rfl
    · symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      apply h
      change l < if n = 0 then 0 else labelBreaks f (n - 1) + 1
      rw [ite_eq_right (by have := x.2; omega)]
      have := labelBreaks_mono f (show (x : ℕ) ≤ n - 1 by have := x.2; omega)
      omega
  rw [runOffset, Finset.card_eq_sum_card_fiberwise (f := fun x : Fin n => labelBreaks f x)
    (t := Finset.range r)]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [hs, Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun x _ => ?_
    rw [Finset.mem_range] at hl
    constructor
    · intro h
      exact ⟨by omega, h⟩
    · exact fun h => h.2
  · intro x hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2

theorem coordinateBlock_ofLabels (x : Fin n) :
    ((ofLabels f).coordinateBlock x : ℕ) = labelBreaks f x := by
  have hmono (y : Fin n) (h : (x : ℕ) ≤ y) : labelBreaks f x ≤ labelBreaks f y :=
    labelBreaks_mono f h
  have h1 : (ofLabels f).runOffset (labelBreaks f x) ≤ x := by
    rw [runOffset_ofLabels]
    have hsub : (Finset.univ.filter fun y : Fin n => labelBreaks f y < labelBreaks f x).image
        Fin.val ⊆ Finset.range x := by
      intro m hm
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      obtain ⟨y, hy, rfl⟩ := hm
      rw [Finset.mem_range]
      by_contra hc
      have := hmono y (by omega)
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this
    exact this
  have h2 : ¬ (ofLabels f).runOffset (labelBreaks f x + 1) ≤ x := by
    rw [runOffset_ofLabels, not_le]
    have hsub : Finset.range (x + 1) ⊆
        (Finset.univ.filter fun y : Fin n => labelBreaks f y < labelBreaks f x + 1).image
          Fin.val := by
      intro m hm
      rw [Finset.mem_range] at hm
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨m, by have := x.2; omega⟩, ?_, rfl⟩
      have := labelBreaks_mono f (show m ≤ x by omega)
      show labelBreaks f m < labelBreaks f x + 1
      omega
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at this
    omega
  have k1 := ((ofLabels f).le_coordinateBlock_iff_runOffset_le _ x).mpr h1
  have k2 := mt ((ofLabels f).le_coordinateBlock_iff_runOffset_le (labelBreaks f x + 1) x).mp h2
  omega

/-- If every level set of the labels is a run of consecutive coordinates, two coordinates share
a block of `ofLabels f` exactly when they have the same label. -/
theorem coordinateBlock_ofLabels_eq_iff
    (hf : ∀ x y z : Fin n, x ≤ z → z ≤ y → f x = f y → f z = f x) (x y : Fin n) :
    (ofLabels f).coordinateBlock x = (ofLabels f).coordinateBlock y ↔ f x = f y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [eq_comm, this y x (not_le.mp hxy).le, eq_comm]
  rw [Fin.ext_iff, coordinateBlock_ofLabels, coordinateBlock_ofLabels]
  obtain ⟨k, hk⟩ : ∃ k, (y : ℕ) = x + k := ⟨y - x, by rw [Fin.le_def] at hxy; omega⟩
  rw [hk, labelBreaks_add, left_eq_add, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    -- the labels agree along the run from `x` to `y`
    suffices H : ∀ j ≤ k, ∀ hj : (x : ℕ) + j < n, f ⟨x + j, hj⟩ = f x by
      have := H k le_rfl (by omega)
      rw [← this]
      congr 1
      exact Fin.ext hk.symm
    intro j
    induction j with
    | zero => intro _ _; rfl
    | succ j ih =>
      intro hj hjn
      have hz := h (x + j) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
      have hz' : ∀ h' : (x : ℕ) + j + 1 < n, f ⟨x + j, by omega⟩ = f ⟨x + j + 1, h'⟩ := by
        by_contra hc
        rw [ite_eq_right hc] at hz
        exact one_ne_zero hz
      calc f ⟨x + (j + 1), hjn⟩ = f ⟨x + j + 1, by omega⟩ :=
            congrArg f (Fin.ext (show (x : ℕ) + (j + 1) = x + j + 1 by omega))
        _ = f ⟨x + j, by omega⟩ := (hz' _).symm
        _ = f x := ih (by omega) (by omega)
  · intro h z hz
    rw [Finset.mem_Ico] at hz
    refine ite_eq_left fun hzn => ?_
    have e1 := hf x y ⟨z, by omega⟩ (by rw [Fin.le_def]; exact hz.1)
      (by rw [Fin.le_def]; show z ≤ (y : ℕ); omega) h
    have e2 := hf x y ⟨z + 1, hzn⟩ (by rw [Fin.le_def]; show (x : ℕ) ≤ z + 1; omega)
      (by rw [Fin.le_def]; show z + 1 ≤ (y : ℕ); omega) h
    rw [e1, e2]

end Labels

end Langlands.GeneralLinear.BlockShape
