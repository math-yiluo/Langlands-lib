import Langlands.BaseChange.Unitary.SimilitudeAdjointEntries
import Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent

/-! # Block-diagonal parts of parabolic similitudes

The block-diagonal part of a block upper triangular similitude is a similitude
with the same multiplier, because the adjoint involution in antidiagonal
coordinates is compatible with the reversed block shape on the conjugate factor.
The resulting projection splits the upper unitriangular radical into its parts
in the Levi and in the parabolic radical. -/

noncomputable section

set_option autoImplicit false

open Topology

namespace Langlands.GeneralLinear.BlockShape

variable {n : ℕ} (B : BlockShape n)

/-- The number of coordinates lying in the blocks before a given block. -/
def blockStart (i : Fin B.length) : ℕ :=
  ∑ k : Fin i.val, B.size (Fin.castLE i.isLt.le k)

theorem val_index (i : Fin B.length) (a : Fin (B.size i)) :
    (B.index i a : ℕ) = B.blockStart i + a := by
  change (B.indexEquiv ⟨i, a⟩ : ℕ) = _
  simp only [indexEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finSigmaFinEquiv_apply]
  rfl

theorem blockStart_add_size_le {i j : Fin B.length} (hij : i < j) :
    B.blockStart i + B.size i ≤ B.blockStart j := by
  have hprefix :
      (∑ k : Fin (i.val + 1), B.size (Fin.castLE i.isLt k)) ≤
        ∑ k : Fin j.val, B.size (Fin.castLE j.isLt.le k) := by
    apply Finset.sum_le_sum_of_injOn (Fin.castLE (show i.val + 1 ≤ j.val from hij))
    · intro x _ y _ h
      exact Fin.ext (congrArg (fun k : Fin j.val => k.val) h)
    · exact Finset.subset_univ _
    · intro k _
      exact le_rfl
    · intro k _ _
      exact Nat.zero_le _
  have hp :
      (∑ k : Fin (i.val + 1), B.size (Fin.castLE i.isLt k)) =
        (∑ k : Fin i.val, B.size (Fin.castLE i.isLt.le k)) + B.size i := by
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [hp] at hprefix
  exact hprefix

theorem coordinateBlock_index (i : Fin B.length) (a : Fin (B.size i)) :
    B.coordinateBlock (B.index i a) = i := by
  change (B.indexEquiv.symm (B.indexEquiv ⟨i, a⟩)).1 = i
  rw [Equiv.symm_apply_apply]

/-- A coordinate lies in a block exactly when it lies in its interval of positions. -/
theorem coordinateBlock_eq_iff (x : Fin n) (i : Fin B.length) :
    B.coordinateBlock x = i ↔
      B.blockStart i ≤ (x : ℕ) ∧ (x : ℕ) < B.blockStart i + B.size i := by
  obtain ⟨⟨j, a⟩, rfl⟩ := B.indexEquiv.surjective x
  change B.coordinateBlock (B.index j a) = i ↔
    B.blockStart i ≤ (B.index j a : ℕ) ∧ (B.index j a : ℕ) < B.blockStart i + B.size i
  rw [B.coordinateBlock_index, B.val_index]
  have ha := a.isLt
  constructor
  · rintro rfl
    omega
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy j i with h | h | h
    · have := B.blockStart_add_size_le h
      omega
    · exact h
    · have := B.blockStart_add_size_le h
      omega

/-- Coordinates in earlier blocks come first. -/
theorem lt_of_coordinateBlock_lt {x y : Fin n}
    (h : B.coordinateBlock x < B.coordinateBlock y) : x < y := by
  have hx := (B.coordinateBlock_eq_iff x _).mp rfl
  have hy := (B.coordinateBlock_eq_iff y _).mp rfl
  have := B.blockStart_add_size_le h
  rw [Fin.lt_def]
  omega

theorem coordinateBlock_mono {x y : Fin n} (h : x ≤ y) :
    B.coordinateBlock x ≤ B.coordinateBlock y :=
  not_lt.mp fun h' => absurd (B.lt_of_coordinateBlock_lt h') (not_lt.mpr h)

/-- Block sizes extended by zero to all natural numbers. -/
private def sizeNat (k : ℕ) : ℕ := if h : k < B.length then B.size ⟨k, h⟩ else 0

private theorem sum_castLE_eq (m : ℕ) (hm : m ≤ B.length) :
    ∑ k : Fin m, B.size (Fin.castLE hm k) = ∑ k ∈ Finset.range m, B.sizeNat k := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) < B.length := lt_of_lt_of_le k.isLt hm
  simp only [sizeNat, dite_eq_left hk]
  rfl

private theorem sum_rev_castLE_eq (m : ℕ) (hm : m ≤ B.length) :
    ∑ k : Fin m, B.size (Fin.castLE hm k).rev =
      ∑ k ∈ Finset.range m, B.sizeNat (B.length - 1 - k) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => B.sizeNat (B.length - 1 - k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) < B.length := lt_of_lt_of_le k.isLt hm
  have hk' : B.length - 1 - (k : ℕ) < B.length := by omega
  simp only [sizeNat, dite_eq_left hk']
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev, Fin.val_castLE]
  omega

private theorem sum_eq_sizeNat : ∑ k ∈ Finset.range B.length, B.sizeNat k = n := by
  rw [← B.sum_castLE_eq B.length le_rfl]
  exact B.sum_eq

/-- The blocks before the reversed position, the block, and the blocks after it fill
all coordinates. -/
theorem blockStart_reverse (i : Fin B.length) :
    B.reverse.blockStart i.rev + B.blockStart i + B.size i = n := by
  have hrev : B.reverse.blockStart i.rev =
      ∑ k ∈ Finset.range (B.length - ((i : ℕ) + 1)), B.sizeNat (B.length - 1 - k) := by
    rw [← B.sum_rev_castLE_eq]
    rfl
  have hstart : B.blockStart i = ∑ k ∈ Finset.range i, B.sizeNat k :=
    B.sum_castLE_eq i i.isLt.le
  have hsize : B.size i = B.sizeNat i := by
    simp only [sizeNat, dite_eq_left i.isLt]
  have hi := i.isLt
  have htail : ∑ k ∈ Finset.range (B.length - ((i : ℕ) + 1)), B.sizeNat (B.length - 1 - k) =
      ∑ k ∈ Finset.Ico ((i : ℕ) + 1) B.length, B.sizeNat k := by
    rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    congr 1
    omega
  rw [hrev, hstart, hsize, htail]
  have htot := B.sum_eq_sizeNat
  rw [← Finset.sum_range_add_sum_Ico _ (show (i : ℕ) + 1 ≤ B.length by omega),
    Finset.sum_range_succ] at htot
  omega

/-- Reversing the coordinates reverses the block labels of the reversed shape. -/
theorem val_coordinateBlock_reverse_rev (x : Fin n) :
    ((B.reverse.coordinateBlock x.rev : Fin B.reverse.length) : ℕ) =
      B.length - 1 - (B.coordinateBlock x : ℕ) := by
  have hx := (B.coordinateBlock_eq_iff x _).mp rfl
  have hs := B.blockStart_reverse (B.coordinateBlock x)
  have hsz : B.reverse.size (B.coordinateBlock x).rev = B.size (B.coordinateBlock x) := by
    change B.size (B.coordinateBlock x).rev.rev = _
    rw [Fin.rev_rev]
  have hxl := x.isLt
  have hrv : ((B.coordinateBlock x).rev : ℕ) = B.length - ((B.coordinateBlock x : ℕ) + 1) :=
    Fin.val_rev _
  have key := (B.reverse.coordinateBlock_eq_iff x.rev (B.coordinateBlock x).rev).mpr
    (by rw [hsz, Fin.val_rev]; omega)
  rw [key]
  change B.length - ((B.coordinateBlock x : ℕ) + 1) = _
  omega

/-- The block label of a reversed coordinate in a shape equal to the reversed shape. -/
theorem val_coordinateBlock_rev_of_eq_reverse {B' : BlockShape n} (h : B' = B.reverse)
    (x : Fin n) :
    ((B'.coordinateBlock x.rev : Fin B'.length) : ℕ) =
      B.length - 1 - (B.coordinateBlock x : ℕ) := by
  subst h
  exact B.val_coordinateBlock_reverse_rev x

end Langlands.GeneralLinear.BlockShape

namespace Langlands.BaseChange.Unitary

open GeneralLinear (BlockShape)

universe u v r

namespace StandardLeviShape

variable {n : ℕ} {D : UnramifiedUnitaryDatum.{u, v} n} (P : StandardLeviShape D)

/-- The block of a coordinate in one coefficient factor. -/
abbrev blockOf (w : D.W) (x : Fin n) : Fin (P.blocks w).length :=
  (P.blocks w).coordinateBlock x

theorem blockOf_bar_rev_lt_iff (w : D.W) (i j : Fin n) :
    P.blockOf (D.bar w) i.rev < P.blockOf (D.bar w) j.rev ↔
      P.blockOf w j < P.blockOf w i := by
  unfold blockOf
  rw [Fin.lt_def, Fin.lt_def,
    (P.blocks w).val_coordinateBlock_rev_of_eq_reverse (P.reverseBlocks w) i,
    (P.blocks w).val_coordinateBlock_rev_of_eq_reverse (P.reverseBlocks w) j]
  have hi := ((P.blocks w).coordinateBlock i).isLt
  have hj := ((P.blocks w).coordinateBlock j).isLt
  omega

theorem blockOf_bar_rev_eq_iff (w : D.W) (i j : Fin n) :
    P.blockOf (D.bar w) i.rev = P.blockOf (D.bar w) j.rev ↔
      P.blockOf w i = P.blockOf w j := by
  unfold blockOf
  rw [Fin.ext_iff, Fin.ext_iff,
    (P.blocks w).val_coordinateBlock_rev_of_eq_reverse (P.reverseBlocks w) i,
    (P.blocks w).val_coordinateBlock_rev_of_eq_reverse (P.reverseBlocks w) j]
  have hi := ((P.blocks w).coordinateBlock i).isLt
  have hj := ((P.blocks w).coordinateBlock j).isLt
  omega

/-- The entries below the diagonal blocks vanish in every factor. -/
def IsBlockUpper (x : D.R) : Prop :=
  ∀ (w : D.W) (i j : Fin n), P.blockOf w j < P.blockOf w i → x w i j = 0

/-- The diagonal-block part of a matrix in every factor. -/
def blockDiag (x : D.R) : D.R :=
  fun w i j => if P.blockOf w i = P.blockOf w j then x w i j else 0

theorem blockDiag_apply (x : D.R) (w : D.W) (i j : Fin n) :
    P.blockDiag x w i j = if P.blockOf w i = P.blockOf w j then x w i j else 0 := rfl

theorem isBlockUpper_one : P.IsBlockUpper 1 := by
  intro w i j h
  have hij : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ h
  change (1 : Matrix (Fin n) (Fin n) (D.B w)) i j = 0
  rw [Matrix.one_apply_ne hij]

theorem isBlockUpper_mul {x y : D.R} (hx : P.IsBlockUpper x) (hy : P.IsBlockUpper y) :
    P.IsBlockUpper (x * y) := by
  intro w i j h
  change (x w * y w) i j = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge (P.blockOf w k) (P.blockOf w i) with hk | hk
  · rw [hx w i k hk, zero_mul]
  · rw [hy w k j (lt_of_lt_of_le h hk), mul_zero]

theorem blockDiag_one : P.blockDiag 1 = 1 := by
  funext w i j
  rw [blockDiag_apply]
  split_ifs with h
  · rfl
  · change 0 = (1 : Matrix (Fin n) (Fin n) (D.B w)) i j
    have hij : i ≠ j := by
      rintro rfl
      exact h rfl
    rw [Matrix.one_apply_ne hij]

theorem blockDiag_mul {x y : D.R} (hx : P.IsBlockUpper x) (hy : P.IsBlockUpper y) :
    P.blockDiag (x * y) = P.blockDiag x * P.blockDiag y := by
  funext w i j
  rw [blockDiag_apply]
  change _ = (P.blockDiag x w * P.blockDiag y w) i j
  rw [Matrix.mul_apply]
  split_ifs with hij
  · change (x w * y w) i j = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [blockDiag_apply, blockDiag_apply]
    by_cases hik : P.blockOf w i = P.blockOf w k
    · rw [ite_eq_left hik, ite_eq_left (hik.symm.trans hij)]
    · rw [ite_eq_right hik, zero_mul]
      rcases lt_or_gt_of_ne hik with h | h
      · rw [hy w k j (hij ▸ h), mul_zero]
      · rw [hx w i k h, zero_mul]
  · symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [blockDiag_apply, blockDiag_apply]
    by_cases h1 : P.blockOf w i = P.blockOf w k
    · by_cases h2 : P.blockOf w k = P.blockOf w j
      · exact absurd (h1.trans h2) hij
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

end StandardLeviShape

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

variable (P : StandardLeviShape C.unitary)

theorem isBlockUpper_adjoint {x : C.unitary.R} (hx : P.IsBlockUpper x) :
    P.IsBlockUpper (C.adjoint x) := by
  intro w i j h
  rw [C.adjoint_entry, hx (C.unitary.bar w) j.rev i.rev
    ((P.blockOf_bar_rev_lt_iff w i j).mpr h), map_zero]

theorem blockDiag_adjoint (x : C.unitary.R) :
    P.blockDiag (C.adjoint x) = C.adjoint (P.blockDiag x) := by
  funext w i j
  rw [StandardLeviShape.blockDiag_apply, C.adjoint_entry, C.adjoint_entry,
    StandardLeviShape.blockDiag_apply]
  by_cases h : P.blockOf w i = P.blockOf w j
  · have h' : P.blockOf (C.unitary.bar w) j.rev = P.blockOf (C.unitary.bar w) i.rev :=
      (P.blockOf_bar_rev_eq_iff w j i).mpr h.symm
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ P.blockOf (C.unitary.bar w) j.rev = P.blockOf (C.unitary.bar w) i.rev :=
      fun he => h ((P.blockOf_bar_rev_eq_iff w j i).mp he).symm
    simp only [h, h', ↓reduceIte, map_zero]

theorem isBlockUpper_scalarMatrix (s : S) : P.IsBlockUpper (C.scalarMatrix s) := by
  intro w i j h
  rw [C.scalarMatrix_apply, ite_eq_right]
  rintro rfl
  exact lt_irrefl _ h

theorem blockDiag_scalarMatrix (s : S) :
    P.blockDiag (C.scalarMatrix s) = C.scalarMatrix s := by
  funext w i j
  rw [StandardLeviShape.blockDiag_apply]
  split_ifs with h
  · rfl
  · rw [C.scalarMatrix_apply, ite_eq_right]
    rintro rfl
    exact h rfl

/-- Membership in the standard parabolic is block upper triangularity. -/
theorem mem_standardParabolic_iff (g : C.G) :
    g ∈ C.standardParabolic P ↔ P.IsBlockUpper (C.matrixUnit g).val := by
  change (∀ w ∈ Set.univ, MulEquiv.piUnits (C.matrixUnit g) w ∈
    (P.blocks w).parabolic (C.unitary.B w)) ↔ _
  simp only [Set.mem_univ, true_implies]
  refine forall_congr' fun w => ?_
  rw [BlockShape.mem_parabolic_iff]
  constructor
  · intro h i j hij
    obtain ⟨⟨k, a⟩, rfl⟩ := (P.blocks w).indexEquiv.surjective i
    obtain ⟨⟨l, b⟩, rfl⟩ := (P.blocks w).indexEquiv.surjective j
    have hlk : l < k := by
      change (P.blocks w).coordinateBlock ((P.blocks w).index l b) <
        (P.blocks w).coordinateBlock ((P.blocks w).index k a) at hij
      rwa [BlockShape.coordinateBlock_index, BlockShape.coordinateBlock_index] at hij
    exact h k l a b hlk
  · intro h k l a b hlk
    apply h ((P.blocks w).index k a) ((P.blocks w).index l b)
    change (P.blocks w).coordinateBlock ((P.blocks w).index l b) <
      (P.blocks w).coordinateBlock ((P.blocks w).index k a)
    rwa [BlockShape.coordinateBlock_index, BlockShape.coordinateBlock_index]

theorem isClosed_standardParabolic [IsTopologicalRing S] :
    IsClosed (C.standardParabolic P : Set C.G) :=
  (isClosed_set_pi fun w _ => (P.blocks w).isClosed_parabolic (C.unitary.B w)).preimage
    (ContinuousMulEquiv.piUnits.continuous.comp C.continuous_matrixUnit)

end SimilitudeModel

end Langlands.BaseChange.Unitary
