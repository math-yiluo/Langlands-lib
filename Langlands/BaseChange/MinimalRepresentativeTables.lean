import Langlands.BaseChange.ChainCosetCompression
import Langlands.BaseChange.RepeatedBlockShape
import Langlands.Representation.Geometric.WeylMinimalRepresentativeProof
import Langlands.Group.GL.TriangularParabolic

/-!
# Minimal double coset representatives and tables

Let `B` and `C` be block shapes of `n`. A permutation `w` of `Fin n` is a minimal representative
(`IsMinimalRepresentative B C w`) when it increases on the blocks of `B` and its inverse increases
on the blocks of `C`. Its *table* has, in row `i` and column `j`, the number of coordinates of the
`j`-th block of `B` that `w` sends into the `i`-th block of `C`. This module proves that the table
gives a bijection between the minimal representatives and the tables of natural numbers with row
sums the sizes of `C` and column sums the sizes of `B` (Waldspurger's bijection between `W'` and
`M(β, λ)` in the proof of lemma IV 3). It also describes the jumps of the composition chain of `C`
restricted along `w` to a block of `B` by the corresponding column of the table, computes their
jump counts, and defines the block shape `genShape v` of a composition `v` with zero parts
allowed. See the paired Markdown.
-/

noncomputable section

open Langlands.GeneralLinear Langlands.Geometric

namespace Langlands.BaseChange

namespace MinimalRepresentativeTables

/-! ### Concatenated segments -/

section Segments

variable {T : ℕ}

/-- The number of coordinates in the segments before `i`, for segments of sizes `v`. -/
def segmentStart (v : Fin T → ℕ) (i : Fin T) : ℕ :=
  ∑ i' ∈ Finset.univ.filter (fun i' => i' < i), v i'

theorem val_finSigmaFinEquiv (v : Fin T → ℕ) (p : (i : Fin T) × Fin (v i)) :
    (finSigmaFinEquiv p : ℕ) = segmentStart v p.1 + p.2 := by
  rw [finSigmaFinEquiv_apply, segmentStart]
  congr 1
  refine Finset.sum_bij (fun i _ => Fin.castLE p.1.2.le i) (fun i _ => ?_)
    (fun i _ j _ h => Fin.castLE_injective _ h) (fun j hj => ?_) (fun i _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.lt_def.mpr (by simp)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.val, Fin.lt_def.mp hj⟩, Finset.mem_univ _, ?_⟩
    ext
    simp

theorem segmentStart_add_le (v : Fin T → ℕ) {i i' : Fin T} (h : i < i') :
    segmentStart v i + v i ≤ segmentStart v i' := by
  unfold segmentStart
  rw [add_comm, ← Finset.sum_insert (s := Finset.univ.filter fun x => x < i) (by simp)]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with rfl | hx
  · exact h
  · exact hx.trans h

/-- The numbering of the concatenated segments is the lexicographic order. -/
theorem finSigmaFinEquiv_lt_iff (v : Fin T → ℕ) (p q : (i : Fin T) × Fin (v i)) :
    finSigmaFinEquiv p < finSigmaFinEquiv q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ (p.2 : ℕ) < q.2) :=
  Langlands.GeneralLinear.BlockShape.finSigmaFinEquiv_lt_iff p q

theorem indexEquiv_lt_iff {n : ℕ} (B : BlockShape n) (p q : B.Index) :
    B.indexEquiv p < B.indexEquiv q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ (p.2 : ℕ) < q.2) := by
  rw [← finSigmaFinEquiv_lt_iff]
  simp only [BlockShape.indexEquiv, Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast]

variable {N : ℕ}

/-- The segment containing a coordinate, for consecutive segments of sizes `v`. -/
def stepIndex (v : Fin T → ℕ) (hv : ∑ i, v i = N) (a : Fin N) : Fin T :=
  (finSigmaFinEquiv.symm (Fin.cast hv.symm a)).1

theorem stepIndex_monotone (v : Fin T → ℕ) (hv : ∑ i, v i = N) : Monotone (stepIndex v hv) := by
  intro a b hab
  by_contra h
  push Not at h
  have key := (finSigmaFinEquiv_lt_iff v (finSigmaFinEquiv.symm (Fin.cast hv.symm b))
    (finSigmaFinEquiv.symm (Fin.cast hv.symm a))).mpr (Or.inl h)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Fin.lt_def] at key
  simp only [Fin.val_cast] at key
  exact absurd (Fin.le_def.mp hab) (by omega)

theorem card_stepIndex_eq (v : Fin T → ℕ) (hv : ∑ i, v i = N) (i : Fin T) :
    (Finset.univ.filter fun a : Fin N => stepIndex v hv a = i).card = v i := by
  rw [Finset.card_filter]
  have h := Equiv.sum_comp (finSigmaFinEquiv.trans (finCongr hv))
    (fun a : Fin N => if stepIndex v hv a = i then 1 else 0)
  rw [← h, Fintype.sum_sigma]
  simp [stepIndex]

/-- For monotone `κ`, the coordinates with `κ a < i` form an initial segment. -/
theorem lt_card_filter_iff {κ : Fin N → Fin T} (hκ : Monotone κ) (a : Fin N) (i : Fin T) :
    (a : ℕ) < (Finset.univ.filter fun a' => κ a' < i).card ↔ κ a < i := by
  constructor
  · intro h
    by_contra hai
    push Not at hai
    have hsub : (Finset.univ.filter fun a' => κ a' < i) ⊆ Finset.Iio a := by
      intro a' ha'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha'
      rw [Finset.mem_Iio]
      by_contra h'
      push Not at h'
      exact absurd (hai.trans (hκ h')) (not_le.mpr ha')
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have hsub : Finset.Iic a ⊆ (Finset.univ.filter fun a' => κ a' < i) := by
      intro a' ha'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_lt (hκ (Finset.mem_Iic.mp ha')) h
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

theorem card_filter_lt_eq_sum (κ : Fin N → Fin T) (i : Fin T) :
    (Finset.univ.filter fun a => κ a < i).card =
      ∑ i' ∈ Finset.univ.filter (fun i' => i' < i),
        (Finset.univ.filter fun a => κ a = i').card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := κ) (t := Finset.univ.filter fun i' => i' < i)
    (fun a ha => by simpa using ha)]
  refine Finset.sum_congr rfl fun i' hi' => ?_
  rw [Finset.filter_filter]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨h ▸ hi', h⟩

/-- A monotone map `Fin N → Fin T` is determined by the sizes of its fibers. -/
theorem eq_of_monotone_of_card {κ κ' : Fin N → Fin T} (hκ : Monotone κ) (hκ' : Monotone κ')
    (h : ∀ i, (Finset.univ.filter fun a => κ a = i).card =
      (Finset.univ.filter fun a => κ' a = i).card) : κ = κ' := by
  have key : ∀ a i, κ a < i ↔ κ' a < i := by
    intro a i
    rw [← lt_card_filter_iff hκ, ← lt_card_filter_iff hκ', card_filter_lt_eq_sum,
      card_filter_lt_eq_sum]
    simp only [h]
  funext a
  apply le_antisymm
  · exact not_lt.mp fun hlt => lt_irrefl _ ((key a _).mpr hlt)
  · exact not_lt.mp fun hlt => lt_irrefl _ ((key a _).mp hlt)

/-- A monotone map whose fibers have sizes `v` is `stepIndex v`. -/
theorem eq_stepIndex {κ : Fin N → Fin T} (hκ : Monotone κ) {v : Fin T → ℕ}
    (hv : ∑ i, v i = N) (h : ∀ i, (Finset.univ.filter fun a => κ a = i).card = v i) :
    κ = stepIndex v hv :=
  eq_of_monotone_of_card hκ (stepIndex_monotone v hv)
    (fun i => (h i).trans (card_stepIndex_eq v hv i).symm)

/-- The decreasing step function of segments of sizes `v`: on the `i`-th segment it takes the
value `T - 1 - i`. -/
def stepJumps (v : Fin T → ℕ) (hv : ∑ i, v i = N) (a : Fin N) : ℤ :=
  (((stepIndex v hv a).rev : ℕ) : ℤ)

theorem stepJumps_antitone (v : Fin T → ℕ) (hv : ∑ i, v i = N) : Antitone (stepJumps v hv) := by
  intro a b hab
  have h : (stepIndex v hv a : ℕ) ≤ stepIndex v hv b := stepIndex_monotone v hv hab
  have hb := (stepIndex v hv b).isLt
  simp only [stepJumps, Fin.val_rev]
  omega

/-- The number of coordinates at which the decreasing step function of `v` is congruent to `y`
modulo `T` is the size of the segment with index `(T - 1 - y) mod T`. -/
theorem jumpCount_stepJumps (v : Fin T → ℕ) (hv : ∑ i, v i = N) (hT : 0 < T) (y : ℤ) :
    DiagonalChainCoset.jumpCount T (stepJumps v hv) y =
      v ⟨((T - 1 - y) % T).toNat, by
        have h1 := Int.emod_nonneg ((T : ℤ) - 1 - y) (by omega : (T : ℤ) ≠ 0)
        have h2 := Int.emod_lt_of_pos ((T : ℤ) - 1 - y) (by omega : (0 : ℤ) < T)
        omega⟩ := by
  rw [← card_stepIndex_eq v hv]
  unfold DiagonalChainCoset.jumpCount
  congr 1
  ext a
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  simp only [stepJumps, Fin.val_rev, Fin.ext_iff]
  have h1 := Int.emod_nonneg ((T : ℤ) - 1 - y) (by omega : (T : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos ((T : ℤ) - 1 - y) (by omega : (0 : ℤ) < T)
  have ha := (stepIndex v hv a).isLt
  have key : (((T - ((stepIndex v hv a : ℕ) + 1) : ℕ) : ℤ)) =
      T - 1 - (stepIndex v hv a : ℕ) := by
    omega
  rw [key, show y - ((T : ℤ) - 1 - (stepIndex v hv a : ℕ)) =
      -(((T : ℤ) - 1 - y) - (stepIndex v hv a : ℕ)) by ring, Int.dvd_neg,
    ← Int.modEq_iff_dvd, Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- The jump count of the decreasing step function of `v` at `y` is the size `v i` of the segment
with `i ≡ T - 1 - y (mod T)`. -/
theorem jumpCount_stepJumps_of_dvd (v : Fin T → ℕ) (hv : ∑ i, v i = N) (y : ℤ) (i : Fin T)
    (h : (T : ℤ) ∣ (T - 1 - y) - i) :
    DiagonalChainCoset.jumpCount T (stepJumps v hv) y = v i := by
  have h' : ((i : ℕ) : ℤ) % T = ((T : ℤ) - 1 - y) % T := Int.modEq_iff_dvd.mpr h
  rw [Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)] at h'
  rw [jumpCount_stepJumps v hv i.pos y]
  congr 1
  ext
  simp only [← h', Int.toNat_natCast]

end Segments

/-! ### Tables -/

section Tables

variable {p q : ℕ}

/-- The tables of natural numbers with row sums the sizes of `X` and column sums the sizes of
`Y` (Waldspurger's `M(X, Y)`). -/
def Tables (X : BlockShape p) (Y : BlockShape q) : Type :=
  {b : Fin X.length → Fin Y.length → ℕ //
    (∀ i, ∑ j, b i j = X.size i) ∧ ∀ j, ∑ i, b i j = Y.size j}

instance (X : BlockShape p) (Y : BlockShape q) : Finite (Tables X Y) := by
  have hle : ∀ (b : Tables X Y) i j, b.1 i j < p + 1 := by
    intro b i j
    have h1 : b.1 i j ≤ X.size i := by
      have := Finset.single_le_sum (f := fun j => b.1 i j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      rwa [b.2.1 i] at this
    have h2 : X.size i ≤ p := by
      have := Finset.single_le_sum (f := fun i => X.size i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      rwa [X.sum_eq] at this
    omega
  refine Finite.of_injective (fun b : Tables X Y => fun i j => (⟨b.1 i j, hle b i j⟩ : Fin (p + 1)))
    fun b b' h => Subtype.ext (funext₂ fun i j => ?_)
  have := congrArg (fun f => (f i j : ℕ)) h
  exact this

noncomputable instance (X : BlockShape p) (Y : BlockShape q) : Fintype (Tables X Y) :=
  Fintype.ofFinite _

variable {n : ℕ}

/-- The table of a permutation: the number of coordinates of the `j`-th block of `B` sent by
`w` into the `i`-th block of `C`. -/
def blockTable (B C : BlockShape n) (w : Equiv.Perm (Fin n)) (i : Fin C.length)
    (j : Fin B.length) : ℕ :=
  (Finset.univ.filter fun a : Fin (B.size j) => blockIndex C (w (B.index j a)) = i).card

theorem sum_index (B : BlockShape n) (f : Fin n → ℕ) :
    ∑ j, ∑ a : Fin (B.size j), f (B.index j a) = ∑ x, f x := by
  have h := Fintype.sum_sigma (fun p : B.Index => f (B.indexEquiv p))
  rw [Equiv.sum_comp B.indexEquiv f] at h
  exact h.symm

theorem card_blockIndex_eq (C : BlockShape n) (i : Fin C.length) :
    (Finset.univ.filter fun y => blockIndex C y = i).card = C.size i := by
  rw [Finset.card_filter, ← sum_index C]
  simp

theorem sum_blockTable_col (B C : BlockShape n) (w : Equiv.Perm (Fin n)) (j : Fin B.length) :
    ∑ i, blockTable B C w i j = B.size j := by
  unfold blockTable
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun a => blockIndex C (w (B.index j a)))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp

theorem sum_blockTable_row (B C : BlockShape n) (w : Equiv.Perm (Fin n)) (i : Fin C.length) :
    ∑ j, blockTable B C w i j = C.size i := by
  unfold blockTable
  simp only [Finset.card_filter]
  rw [sum_index B (fun x => if blockIndex C (w x) = i then 1 else 0)]
  have h := Equiv.sum_comp w (fun y => if blockIndex C y = i then 1 else 0)
  rw [h, ← Finset.card_filter, card_blockIndex_eq]

/-- The table of a permutation as an element of `Tables C B`. -/
def tableOf (B C : BlockShape n) (w : Equiv.Perm (Fin n)) : Tables C B :=
  ⟨blockTable B C w, sum_blockTable_row B C w, sum_blockTable_col B C w⟩

variable {B C : BlockShape n} {w : Equiv.Perm (Fin n)}

theorem monotone_blockIndex_comp (hw : IsMinimalRepresentative B C w) (j : Fin B.length) :
    Monotone fun a => blockIndex C (w (B.index j a)) :=
  fun _ _ hab => blockIndex_monotone C ((hw.1 j).monotone hab)

/-- For a minimal representative, the block of `C` reached from the `a`-th coordinate of the
`j`-th block of `B` is the step function of the `j`-th column of the table. -/
theorem blockIndex_eq_stepIndex (hw : IsMinimalRepresentative B C w) (j : Fin B.length) :
    (fun a => blockIndex C (w (B.index j a))) =
      stepIndex (fun i => blockTable B C w i j) (sum_blockTable_col B C w j) :=
  eq_stepIndex (monotone_blockIndex_comp hw j) _ (fun _ => rfl)

/-- For a minimal representative, the jumps of the composition chain of `C` restricted along
`w` to the `j`-th block of `B` are the decreasing step function of the `j`-th column. -/
theorem restrictedJumps_eq_stepJumps {m : ℕ} {B C : BlockShape (m + 1)}
    {w : Equiv.Perm (Fin (m + 1))} (hw : IsMinimalRepresentative B C w) (j : Fin B.length) :
    (fun a => DiagonalChainCoset.compositionJumps C (w (B.index j a))) =
      stepJumps (fun i => blockTable B C w i j) (sum_blockTable_col B C w j) := by
  funext a
  rw [stepJumps, ← congrFun (blockIndex_eq_stepIndex hw j) a]
  rfl

/-- If the inverse of `w` increases on the blocks of `C`, the order of the values of `w` is
decided by their blocks and then by the order of the arguments. -/
theorem lt_iff_of_inv_strictMono
    (hw : ∀ i, StrictMono fun c : Fin (C.size i) => w.symm (C.index i c)) (x y : Fin n) :
    w y < w x ↔ blockIndex C (w y) < blockIndex C (w x) ∨
      (blockIndex C (w y) = blockIndex C (w x) ∧ y < x) := by
  obtain ⟨⟨i, c⟩, hc⟩ := C.indexEquiv.surjective (w y)
  obtain ⟨⟨i', c'⟩, hc'⟩ := C.indexEquiv.surjective (w x)
  have hy : y = w.symm (C.index i c) := by
    rw [show C.index i c = C.indexEquiv ⟨i, c⟩ from rfl, hc, Equiv.symm_apply_apply]
  have hx : x = w.symm (C.index i' c') := by
    rw [show C.index i' c' = C.indexEquiv ⟨i', c'⟩ from rfl, hc', Equiv.symm_apply_apply]
  rw [← hc, ← hc', indexEquiv_lt_iff]
  simp only [blockIndex, Equiv.symm_apply_apply]
  rcases lt_trichotomy i i' with h | rfl | h
  · simp [h]
  · simp only [lt_irrefl, false_or, true_and]
    rw [hy, hx, (hw i).lt_iff_lt, Fin.lt_def]
  · have h1 : ¬ i < i' := not_lt.mpr h.le
    have h2 : i ≠ i' := h.ne'
    simp [h1, h2]

theorem val_eq_card (w : Equiv.Perm (Fin n)) (x : Fin n) :
    ((w x : Fin n) : ℕ) = (Finset.univ.filter fun y => w y < w x).card := by
  rw [Finset.card_filter]
  have h := Equiv.sum_comp w (fun z => if z < w x then 1 else 0)
  rw [h, ← Finset.card_filter]
  have hI : (Finset.univ.filter fun z => z < w x) = Finset.Iio (w x) := by
    ext z
    simp
  rw [hI, Fin.card_Iio]

/-- **Injectivity of the table.** Two minimal representatives with the same table are equal. -/
theorem eq_of_blockTable_eq {w' : Equiv.Perm (Fin n)} (hw : IsMinimalRepresentative B C w)
    (hw' : IsMinimalRepresentative B C w') (h : blockTable B C w = blockTable B C w') :
    w = w' := by
  have hκ : ∀ x, blockIndex C (w x) = blockIndex C (w' x) := by
    intro x
    obtain ⟨⟨j, a⟩, rfl⟩ := B.indexEquiv.surjective x
    have := eq_of_monotone_of_card (monotone_blockIndex_comp hw j)
      (monotone_blockIndex_comp hw' j) (fun i => congrFun (congrFun h i) j)
    exact congrFun this a
  ext x
  rw [val_eq_card w x, val_eq_card w' x]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [lt_iff_of_inv_strictMono hw.2, lt_iff_of_inv_strictMono hw'.2, hκ x, hκ y]

end Tables

/-! ### The block shape of a sequence of segments -/

section Shapes

/-- An interior position is a cut of `B` exactly when it and its successor lie in different
blocks. -/
theorem mem_cuts_iff_blockIndex_ne {n : ℕ} (B : BlockShape n) (i : Fin (n - 1)) :
    i ∈ B.cuts ↔ blockIndex B ⟨i, by have := i.isLt; omega⟩ ≠
      blockIndex B ⟨i + 1, by have := i.isLt; omega⟩ := by
  rw [Ne, blockIndex_eq_iff_cut_sides]
  constructor
  · intro hi h
    have := (h i hi).mp le_rfl
    change (i : ℕ) + 1 ≤ i at this
    omega
  · intro h
    by_contra hi
    apply h
    intro c hc
    have hne : (c : ℕ) ≠ i := fun h' => hi (Fin.ext h' ▸ hc)
    change (i : ℕ) ≤ c ↔ (i : ℕ) + 1 ≤ c
    omega

/-- A block shape is determined by the relation "lying in the same block". -/
theorem eq_of_blockIndex_eq_iff {n : ℕ} {B B' : BlockShape n}
    (h : ∀ a b, blockIndex B a = blockIndex B b ↔ blockIndex B' a = blockIndex B' b) :
    B = B' := by
  apply BlockShape.cuts_injective
  ext i
  rw [mem_cuts_iff_blockIndex_ne, mem_cuts_iff_blockIndex_ne, Ne, Ne, h]

variable {T N : ℕ}

/-- The block shape of `N` whose blocks are the nonempty segments of sizes `v` (the composition
`v` with its zero parts removed). -/
def genShape (v : Fin T → ℕ) (hv : ∑ i, v i = N) : BlockShape N :=
  ChainCosetCompression.levelShape (stepJumps v hv)

/-- Two coordinates lie in the same block of `genShape v` exactly when they lie in the same
segment. -/
theorem blockIndex_genShape_eq_iff (v : Fin T → ℕ) (hv : ∑ i, v i = N) (a b : Fin N) :
    blockIndex (genShape v hv) a = blockIndex (genShape v hv) b ↔
      stepIndex v hv a = stepIndex v hv b := by
  rw [genShape, ChainCosetCompression.blockIndex_levelShape_eq_iff (stepJumps_antitone v hv)]
  simp only [stepJumps, Nat.cast_inj, Fin.val_inj, Fin.rev_inj]

/-- The segments of the sizes of a block shape are its blocks. -/
theorem stepIndex_size {n : ℕ} (X : BlockShape n) : stepIndex X.size X.sum_eq = blockIndex X :=
  (eq_stepIndex (blockIndex_monotone X) X.sum_eq (card_blockIndex_eq X)).symm

/-- For a composition without zero parts, `genShape` is the composition itself. -/
theorem genShape_size {n : ℕ} (X : BlockShape n) : genShape X.size X.sum_eq = X :=
  eq_of_blockIndex_eq_iff fun a b => by rw [blockIndex_genShape_eq_iff, stepIndex_size]

end Shapes

/-! ### The permutation of a table -/

section Construction

variable {n : ℕ}

/-- Coordinates of `X`, with the `j`-th block cut into consecutive segments of sizes `c j`. -/
def sigmaEquiv (X : BlockShape n) {T : ℕ} (c : Fin X.length → Fin T → ℕ)
    (hc : ∀ j, ∑ i, c j i = X.size j) : ((j : Fin X.length) × (i : Fin T) × Fin (c j i)) ≃ Fin n :=
  (Equiv.sigmaCongrRight fun j => finSigmaFinEquiv.trans (finCongr (hc j))).trans X.indexEquiv

/-- Exchanging the two block indices. -/
def swapEquiv {S T : ℕ} (b : Fin S → Fin T → ℕ) :
    ((j : Fin T) × (i : Fin S) × Fin (b i j)) ≃ ((i : Fin S) × (j : Fin T) × Fin (b i j)) where
  toFun p := ⟨p.2.1, p.1, p.2.2⟩
  invFun p := ⟨p.2.1, p.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The permutation of a table `b` with column sums the sizes of `X` and row sums the sizes of
`Y`: the `i`-th segment of the `j`-th block of `X` is sent, in increasing order, onto the `j`-th
segment of the `i`-th block of `Y`. -/
def tablePerm (X Y : BlockShape n) (b : Fin Y.length → Fin X.length → ℕ)
    (hcol : ∀ j, ∑ i, b i j = X.size j) (hrow : ∀ i, ∑ j, b i j = Y.size i) :
    Equiv.Perm (Fin n) :=
  (sigmaEquiv X (fun j i => b i j) hcol).symm.trans ((swapEquiv b).trans (sigmaEquiv Y b hrow))

variable (X Y : BlockShape n) (b : Fin Y.length → Fin X.length → ℕ)
  (hcol : ∀ j, ∑ i, b i j = X.size j) (hrow : ∀ i, ∑ j, b i j = Y.size i)

theorem tablePerm_apply (j : Fin X.length) (i : Fin Y.length) (k : Fin (b i j)) :
    tablePerm X Y b hcol hrow (X.index j (Fin.cast (hcol j) (finSigmaFinEquiv ⟨i, k⟩))) =
      Y.index i (Fin.cast (hrow i) (finSigmaFinEquiv ⟨j, k⟩)) := by
  have h : X.index j (Fin.cast (hcol j) (finSigmaFinEquiv ⟨i, k⟩)) =
      sigmaEquiv X (fun j i => b i j) hcol ⟨j, i, k⟩ := rfl
  rw [h, tablePerm, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem tablePerm_symm :
    (tablePerm X Y b hcol hrow).symm = tablePerm Y X (fun j i => b i j) hrow hcol := by
  ext x
  rfl

theorem exists_cast_finSigmaFinEquiv {T N : ℕ} (v : Fin T → ℕ) (hv : ∑ i, v i = N)
    (a : Fin N) : ∃ p : (i : Fin T) × Fin (v i), Fin.cast hv (finSigmaFinEquiv p) = a :=
  ⟨finSigmaFinEquiv.symm (Fin.cast hv.symm a), by simp⟩

theorem strictMono_tablePerm (j : Fin X.length) :
    StrictMono fun a => tablePerm X Y b hcol hrow (X.index j a) := by
  intro a a' h
  obtain ⟨⟨i, k⟩, rfl⟩ := exists_cast_finSigmaFinEquiv (fun i => b i j) (hcol j) a
  obtain ⟨⟨i', k'⟩, rfl⟩ := exists_cast_finSigmaFinEquiv (fun i => b i j) (hcol j) a'
  simp only
  rw [tablePerm_apply, tablePerm_apply]
  change Y.indexEquiv ⟨i, _⟩ < Y.indexEquiv ⟨i', _⟩
  rw [indexEquiv_lt_iff]
  have h' : finSigmaFinEquiv (⟨i, k⟩ : (i : Fin Y.length) × Fin (b i j)) <
      finSigmaFinEquiv ⟨i', k'⟩ := by
    rw [Fin.lt_def] at h ⊢
    simpa only [Fin.val_cast] using h
  rw [finSigmaFinEquiv_lt_iff] at h'
  simp only at h' ⊢
  rcases h' with h' | ⟨rfl, h'⟩
  · exact Or.inl h'
  · refine Or.inr ⟨rfl, ?_⟩
    simp only [Fin.val_cast]
    rw [← Fin.lt_def, finSigmaFinEquiv_lt_iff]
    exact Or.inr ⟨rfl, h'⟩

theorem isMinimalRepresentative_tablePerm :
    IsMinimalRepresentative X Y (tablePerm X Y b hcol hrow) := by
  refine ⟨strictMono_tablePerm X Y b hcol hrow, fun i => ?_⟩
  rw [tablePerm_symm]
  exact strictMono_tablePerm Y X (fun j i => b i j) hrow hcol i

theorem blockIndex_tablePerm (j : Fin X.length) (a : Fin (X.size j)) :
    blockIndex Y (tablePerm X Y b hcol hrow (X.index j a)) =
      stepIndex (fun i => b i j) (hcol j) a := by
  obtain ⟨⟨i, k⟩, rfl⟩ := exists_cast_finSigmaFinEquiv (fun i => b i j) (hcol j) a
  rw [tablePerm_apply, blockIndex_index]
  simp [stepIndex]

theorem blockTable_tablePerm :
    blockTable X Y (tablePerm X Y b hcol hrow) = b := by
  funext i j
  unfold blockTable
  simp only [blockIndex_tablePerm]
  exact card_stepIndex_eq _ _ i

end Construction

/-! ### The bijection -/

variable {n : ℕ}

/-- **Minimal representatives and tables.** The table gives a bijection between the minimal
representatives of `B` and `C` and the tables with row sums the sizes of `C` and column sums the
sizes of `B`. -/
def tablesEquiv (B C : BlockShape n) : MinimalRepresentatives B C ≃ Tables C B :=
  Equiv.ofBijective (fun w => tableOf B C w.1)
    ⟨fun w w' h => Subtype.ext (eq_of_blockTable_eq w.2 w'.2 (congrArg Subtype.val h)),
      fun b => ⟨⟨tablePerm B C b.1 b.2.2 b.2.1, isMinimalRepresentative_tablePerm B C _ _ _⟩,
        Subtype.ext (blockTable_tablePerm B C b.1 b.2.2 b.2.1)⟩⟩

@[simp] theorem tablesEquiv_apply (B C : BlockShape n) (w : MinimalRepresentatives B C) :
    ((tablesEquiv B C w).1 : Fin C.length → Fin B.length → ℕ) = blockTable B C w.1 := rfl

end MinimalRepresentativeTables

open MinimalRepresentativeTables

/-- **Minimal double coset representatives and tables** (Waldspurger, proof of lemma IV 3).
* For block shapes `B` and `C` of `n`, the table `w ↦ blockTable B C w` is a bijection from the
  minimal representatives of `B` and `C` onto the tables with row sums the sizes of `C` and column
  sums the sizes of `B`.
* For a minimal representative `w`, the block of `C` containing `w (B.index j a)` is the step
  function `stepIndex` of the `j`-th column of the table; for `n = m + 1` the jumps of the
  composition chain of `C` restricted along `w` to the `j`-th block of `B` are `stepJumps` of that
  column.
* The jump count of `stepJumps v` at `y` is `v i` for `i ≡ T - 1 - y (mod T)`.
* Two coordinates lie in the same block of `genShape v` exactly when they lie in the same segment
  of sizes `v`, and `genShape X.size = X` for every block shape `X`. -/
def MinimalRepresentativeTablesStatement : Prop :=
  (∀ {n : ℕ} (B C : BlockShape n),
    Function.Bijective fun w : MinimalRepresentatives B C => tableOf B C w.1) ∧
  (∀ {n : ℕ} {B C : BlockShape n} {w : Equiv.Perm (Fin n)}, IsMinimalRepresentative B C w →
    ∀ j : Fin B.length, (fun a => blockIndex C (w (B.index j a))) =
      stepIndex (fun i => blockTable B C w i j) (sum_blockTable_col B C w j)) ∧
  (∀ {m : ℕ} {B C : BlockShape (m + 1)} {w : Equiv.Perm (Fin (m + 1))},
    IsMinimalRepresentative B C w → ∀ j : Fin B.length,
      (fun a => DiagonalChainCoset.compositionJumps C (w (B.index j a))) =
        stepJumps (fun i => blockTable B C w i j) (sum_blockTable_col B C w j)) ∧
  (∀ {T N : ℕ} (v : Fin T → ℕ) (hv : ∑ i, v i = N) (y : ℤ) (i : Fin T),
    (T : ℤ) ∣ (T - 1 - y) - i → DiagonalChainCoset.jumpCount T (stepJumps v hv) y = v i) ∧
  (∀ {T N : ℕ} (v : Fin T → ℕ) (hv : ∑ i, v i = N) (a b : Fin N),
    blockIndex (genShape v hv) a = blockIndex (genShape v hv) b ↔
      stepIndex v hv a = stepIndex v hv b) ∧
  ∀ {n : ℕ} (X : BlockShape n), genShape X.size X.sum_eq = X

theorem minimalRepresentativeTables : MinimalRepresentativeTablesStatement :=
  ⟨fun B C => (tablesEquiv B C).bijective, fun hw j => blockIndex_eq_stepIndex hw j,
    fun hw j => restrictedJumps_eq_stepJumps hw j,
    fun v hv y i h => jumpCount_stepJumps_of_dvd v hv y i h,
    fun v hv a b => blockIndex_genShape_eq_iff v hv a b, fun X => genShape_size X⟩

end Langlands.BaseChange
