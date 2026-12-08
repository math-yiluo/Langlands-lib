import Langlands.Representation.Shahidi.ThreeBlockJacquetMeasure
import Langlands.Representation.Shahidi.JacquetRadicalProof

/-! # The two factorizations of a three-block Jacquet point

After reversing three blocks, the cross term in the upper unipotent
matrix is removed by the shear of `threeBlockJacquetChange`. -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear OpenCell HarmonicAnalysis

universe uF

section Algebra

variable {R : Type uF} [CommRing R] {a b c : ℕ}

private def jacquetHeadColumns (Y : Matrix (Fin c) (Fin (a + b)) R) : Matrix (Fin c) (Fin b) R :=
  fun i j => Y i (swappedBlockIndex b a (.inl j))

private def jacquetShearedRows (Y : Matrix (Fin c) (Fin (a + b)) R)
    (Z : Matrix (Fin b) (Fin a) R) : Matrix (Fin (b + c)) (Fin a) R :=
  fun i j => if h : i.val < c then
    Y ⟨i.val, h⟩ (swappedBlockIndex b a (.inr j)) -
      (jacquetHeadColumns Y * Z) ⟨i.val, h⟩ j
  else Z ⟨i.val - c, by have := i.isLt; omega⟩ j

private theorem sum_swapped_upper_row (X : Matrix (Fin c) (Fin b) R)
    (v : Fin (b + c) → R) (i : ℕ) (hi : i < b + c) :
    ∑ j, intertwiningUnipotent b c R X ⟨i, hi⟩ j * v j =
      if h : i < c then
        v ⟨i, hi⟩ + ∑ j : Fin b, X ⟨i, h⟩ j * v ⟨c + j.val, by have := j.isLt; omega⟩
      else v ⟨i, hi⟩ := by
  rw [← (finCongr (Nat.add_comm c b)).sum_comp]
  simp only [intertwiningUnipotent_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  split_ifs with h
  · have e : Fin.cast (Nat.add_comm b c) (⟨i, hi⟩ : Fin (b + c)) =
        Fin.castAdd b ⟨i, h⟩ := Fin.ext rfl
    rw [e, sum_upper_mul_castAdd]
    congr 1
  · have e : Fin.cast (Nat.add_comm b c) (⟨i, hi⟩ : Fin (b + c)) =
        Fin.natAdd c ⟨i - c, by omega⟩ := Fin.ext (by simp; omega)
    rw [e, Fin.sum_univ_add]
    simp only [upper_second_first, zero_mul, Finset.sum_const_zero, zero_add,
      upper_second_second, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    ext
    simp
    omega

set_option maxHeartbeats 1000000 in
private theorem reindex_jacquet_unipotents (Y : Matrix (Fin c) (Fin (a + b)) R)
    (Z : Matrix (Fin b) (Fin a) R) :
    GeneralLinear.reindex (finCongr (Nat.add_assoc a b c))
      (swapRank (a + b) c R
        (blockSum ((1 : GeneralLinear c R), intertwiningUnipotent a b R Z) *
          upper c (a + b) R Y)) =
    swapRank a (b + c) R
      (blockSum (intertwiningUnipotent b c R (jacquetHeadColumns Y),
        (1 : GeneralLinear a R)) * upper (b + c) a R (jacquetShearedRows Y Z)) := by
  apply Units.ext
  ext i j
  change (blockSum ((1 : GeneralLinear c R), intertwiningUnipotent a b R Z) *
      upper c (a + b) R Y) (Fin.cast (by omega) i) (Fin.cast (by omega) j) =
    (blockSum (intertwiningUnipotent b c R (jacquetHeadColumns Y), (1 : GeneralLinear a R)) *
      upper (b + c) a R (jacquetShearedRows Y Z)) (Fin.cast (by omega) i) (Fin.cast (by omega) j)
  rw [blockSum_one_mul_upper_apply, blockSum_mul_one_upper_apply]
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.val_cast]
  by_cases hjl : (j : ℕ) < b + c
  · simp only [hjl, dite_true]
    simp only [intertwiningUnipotent_apply, upper_apply_val, Fin.val_cast, jacquetHeadColumns,
      Fin.val_mk]
    by_cases hil : (i : ℕ) < b + c
    · simp only [hil, dite_true]
      by_cases hit : (i : ℕ) < c
      · simp only [hit, ite_true, dite_true]
        rfl
      · simp only [hit, ite_false, dite_false]
        by_cases hjt : (j : ℕ) < c
        · have hij : (i : ℕ) ≠ j := by omega
          simp [hjt, hij]
        · have hd : ¬ (b ≤ (j : ℕ) - c) := by omega
          by_cases hij : (i : ℕ) = j
          · simp [hjt, hij]
          · have hs : (i : ℕ) - c ≠ (j : ℕ) - c := by omega
            simp [hjt, hij, hs, hd]
    · have hit : ¬ (i : ℕ) < c := by omega
      simp only [hil, dite_false, hit, ite_false]
      have hij : (i : ℕ) ≠ j := by omega
      by_cases hjt : (j : ℕ) < c
      · simp [hjt, hij]
      · have hd : ¬ ((i : ℕ) - c < b) := by omega
        have hs : (i : ℕ) - c ≠ (j : ℕ) - c := by omega
        simp [hjt, hij, hs, hd]
  · have hjt : ¬ (j : ℕ) < c := by omega
    simp only [hjl, dite_false, hjt]
    by_cases hil : (i : ℕ) < b + c
    · simp only [hil, dite_true]
      rw [sum_swapped_upper_row]
      have hz (k : Fin b) :
          jacquetShearedRows Y Z ⟨c + k.val, by omega⟩
            ⟨(j : ℕ) - (b + c), by omega⟩ = Z k ⟨(j : ℕ) - (b + c), by omega⟩ := by
        simp only [jacquetShearedRows, show ¬ (c + k.val < c) by omega, dite_false]
        congr 1
        ext
        simp
      simp only [hz]
      by_cases hit : (i : ℕ) < c
      · simp only [hit, ite_true, dite_true]
        rw [upper_apply_val]
        simp only [Fin.val_cast]
        have hij : (i : ℕ) ≠ j := by omega
        have htj : c ≤ (j : ℕ) := by omega
        simp only [hij, ite_false, hit, dite_true, htj, jacquetShearedRows, Fin.val_mk,
          Matrix.mul_apply]
        have hc : (⟨(j : ℕ) - c, by omega⟩ : Fin (a + b)) =
            swappedBlockIndex b a (.inr ⟨(j : ℕ) - (b + c), by omega⟩) := by
          ext
          simp
          omega
        rw [hc]
        ring
      · simp only [hit, ite_false, dite_false, intertwiningUnipotent_apply, upper_apply_val,
          Fin.val_cast]
        have hij : (i : ℕ) - c ≠ (j : ℕ) - c := by omega
        have hid : (i : ℕ) - c < b := by omega
        have hjd : b ≤ (j : ℕ) - c := by omega
        simp only [hij, ite_false, hid, dite_true, hjd, jacquetShearedRows, hit,
          dite_false]
        congr 1
        ext
        simp
        omega
    · have hit : ¬ (i : ℕ) < c := by omega
      simp only [hil, dite_false, hit, ite_false, intertwiningUnipotent_apply, upper_apply_val,
        Fin.val_cast]
      have hd : ¬ ((i : ℕ) - c < b) := by omega
      by_cases hij : (i : ℕ) = j
      · simp [hij]
      · have hs : (i : ℕ) - c ≠ (j : ℕ) - c := by omega
        simp [hij, hs, hd]

set_option maxHeartbeats 800000 in
private theorem reindex_jacquet_weyl :
    GeneralLinear.reindex (finCongr (Nat.add_assoc a b c))
      (blockWeyl (a + b) c R *
        swapRank (a + b) c R (blockSum ((1 : GeneralLinear c R), blockWeyl a b R))) =
    blockWeyl a (b + c) R *
      swapRank a (b + c) R (blockSum (blockWeyl b c R, (1 : GeneralLinear a R))) := by
  apply Units.ext
  ext i j
  change (blockWeyl (a + b) c R *
      swapRank (a + b) c R (blockSum ((1 : GeneralLinear c R), blockWeyl a b R)))
    (Fin.cast (by omega) i) (Fin.cast (by omega) j) = _
  rw [blockWeyl_mul_apply, blockWeyl_mul_apply, swapRank_apply, swapRank_apply,
    blockSum_apply_val, blockSum_apply_val]
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.val_cast, blockWeylPermutation_symm_val, one_apply_gl, Fin.ext_iff,
    blockWeyl_apply_val]
  by_cases h1 : (i : ℕ) < a <;> by_cases h2 : (i : ℕ) < a + b <;>
    by_cases h3 : (j : ℕ) < c <;> by_cases h4 : (j : ℕ) - c < b <;>
    by_cases h5 : (j : ℕ) < b + c <;>
    simp only [h1, h2, h3, h4, h5, ite_true, ite_false, dite_true, dite_false] <;>
    split_ifs <;> first | rfl | omega

end Algebra

section Coordinates

variable {F : Type uF} [CommRing F] [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableNeg F]
  [MeasurableMul₂ F] {a b c : ℕ}

private theorem threeBlockJacquetChange_eq (Y : Matrix (Fin c) (Fin (a + b)) F)
    (Z : Matrix (Fin b) (Fin a) F) :
    threeBlockJacquetChange (Y, Z) = (jacquetHeadColumns Y, jacquetShearedRows Y Z) := by
  obtain ⟨h₁, h₂⟩ := threeBlockJacquetChange_blocks Y Z
  refine Prod.ext h₁ (swappedRowSplit.injective ?_)
  rw [h₂, swappedRowSplit_apply]
  refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => funext fun j => ?_)
  · change Y i (swappedBlockIndex b a (.inr j)) - (jacquetHeadColumns Y * Z) i j =
      jacquetShearedRows Y Z (swappedBlockIndex c b (.inl i)) j
    have hi : (swappedBlockIndex c b (.inl i)).val < c := i.isLt
    symm
    unfold jacquetShearedRows
    exact dite_eq_left hi
  · simp only [jacquetShearedRows, swappedBlockIndex_inr_val,
      show ¬ c + i.val < c by omega, dite_false, Nat.add_sub_cancel_left, Fin.eta]

/-- The two iterated Weyl and radical factorizations give the same point of
the three-block open cell after transporting the rank by associativity. -/
theorem reindex_threeBlockJacquetPoint (Y : Matrix (Fin c) (Fin (a + b)) F)
    (Z : Matrix (Fin b) (Fin a) F) :
    GeneralLinear.reindex (finCongr (Nat.add_assoc a b c))
      (blockSum (blockWeyl a b F * intertwiningUnipotent a b F Z, (1 : GeneralLinear c F)) *
        (blockWeyl (a + b) c F * intertwiningUnipotent (a + b) c F Y)) =
    blockSum ((1 : GeneralLinear a F), blockWeyl b c F *
        intertwiningUnipotent b c F (threeBlockJacquetChange (Y, Z)).1) *
      (blockWeyl a (b + c) F * intertwiningUnipotent a (b + c) F
        (threeBlockJacquetChange (Y, Z)).2) := by
  rw [threeBlockJacquetChange_eq]
  have hL : blockSum (blockWeyl a b F * intertwiningUnipotent a b F Z, (1 : GeneralLinear c F)) *
      (blockWeyl (a + b) c F * intertwiningUnipotent (a + b) c F Y) =
    (blockWeyl (a + b) c F *
        swapRank (a + b) c F (blockSum ((1 : GeneralLinear c F), blockWeyl a b F))) *
      swapRank (a + b) c F
        (blockSum ((1 : GeneralLinear c F), intertwiningUnipotent a b F Z) *
          upper c (a + b) F Y) := by
    rw [← mul_assoc, blockSum_mul_blockWeyl,
      show intertwiningUnipotent (a + b) c F Y =
        swapRank (a + b) c F (upper c (a + b) F Y) from rfl, map_mul]
    have h : blockSum ((1 : GeneralLinear c F), blockWeyl a b F * intertwiningUnipotent a b F Z) =
        blockSum ((1 : GeneralLinear c F), blockWeyl a b F) *
          blockSum ((1 : GeneralLinear c F), intertwiningUnipotent a b F Z) := by
      rw [← map_mul, Prod.mk_mul_mk, one_mul]
    rw [h, map_mul]
    group
  have hR : blockSum ((1 : GeneralLinear a F), blockWeyl b c F *
        intertwiningUnipotent b c F (jacquetHeadColumns Y)) *
      (blockWeyl a (b + c) F * intertwiningUnipotent a (b + c) F (jacquetShearedRows Y Z)) =
    (blockWeyl a (b + c) F *
        swapRank a (b + c) F (blockSum (blockWeyl b c F, (1 : GeneralLinear a F)))) *
      swapRank a (b + c) F
        (blockSum (intertwiningUnipotent b c F (jacquetHeadColumns Y), (1 : GeneralLinear a F)) *
          upper (b + c) a F (jacquetShearedRows Y Z)) := by
    rw [← mul_assoc, blockSum_one_mul_blockWeyl,
      show intertwiningUnipotent a (b + c) F (jacquetShearedRows Y Z) =
        swapRank a (b + c) F (upper (b + c) a F (jacquetShearedRows Y Z)) from rfl, map_mul]
    have h : blockSum (blockWeyl b c F * intertwiningUnipotent b c F (jacquetHeadColumns Y),
        (1 : GeneralLinear a F)) =
      blockSum (blockWeyl b c F, (1 : GeneralLinear a F)) *
        blockSum (intertwiningUnipotent b c F (jacquetHeadColumns Y), (1 : GeneralLinear a F)) := by
      rw [← map_mul, Prod.mk_mul_mk, one_mul]
    rw [h, map_mul]
    group
  rw [hL, hR, map_mul, reindex_jacquet_weyl, reindex_jacquet_unipotents]

end Coordinates

section Character

variable {F : Type uF} [Field F] [TopologicalSpace F] [MeasurableSpace F]
  [MeasurableAdd₂ F] [MeasurableNeg F] [MeasurableMul₂ F] {a b c : ℕ}

/-- In the two factorizations the same two simple-root coordinates enter the
Jacquet character. The cross term lies in the corner away from these roots. -/
theorem threeBlockJacquetChange_kernels (ψ : UnitaryAdditiveCharacter F)
    (Y : Matrix (Fin (c + 1)) (Fin ((a + 1) + (b + 1))) F)
    (Z : Matrix (Fin (b + 1)) (Fin (a + 1)) F) :
    intertwiningJacquetKernel (a + 1 + b) c ψ Y * intertwiningJacquetKernel a b ψ Z =
      intertwiningJacquetKernel b c ψ (threeBlockJacquetChange (Y, Z)).1 *
        intertwiningJacquetKernel a (b + 1 + c) ψ (threeBlockJacquetChange (Y, Z)).2 := by
  have hY : jacquetHeadColumns Y (Fin.last c) 0 = Y (Fin.last c) 0 := rfl
  have hZ : jacquetShearedRows Y Z (Fin.last (b + 1 + c)) 0 = Z (Fin.last b) 0 := by
    have h : ¬ (Fin.last (b + 1 + c)).val < c + 1 := by simp
    rw [jacquetShearedRows, dite_eq_right h]
    congr 1
    ext
    simp
    omega
  simp only [threeBlockJacquetChange_eq, intertwiningJacquetKernel_eq_neg_corner, hY, hZ]

end Character

end Langlands.Shahidi
