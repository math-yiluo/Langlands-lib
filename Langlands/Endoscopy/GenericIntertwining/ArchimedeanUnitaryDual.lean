import Langlands.Endoscopy.Classical.TitsCentralLatticeProof
import Langlands.Endoscopy.Classical.TitsUnitary
import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointModel
import Langlands.Endoscopy.Real.TemperedParameter.ResidualCocycle

/-! # Matrix embedding of a unitary dual Levi

The two GL coordinates of a restriction of scalars are independent. The
alternating signs in the opposite blocks make the pinned action exchange
these coordinates exactly, for both parities of the total dimension.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint

open ClassicalTits ClassicalWeight MatrixWeight
open SplitBC (Family Index blockPos cutLabel)
open SplitBC.LeviBlocks
open Langlands.Endoscopy.Parameter (ComplexGL)
open Langlands.Endoscopy.Parameter.UnitaryExtension (theta)
open Langlands.Endoscopy.Real.TemperedParameter (theta_matrix)
open scoped _root_.Matrix Classical

variable (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n)

theorem unitaryLevel_fits : Twist.unitary.Fits (ClassicalTits.Unitary.level b c) := by
  refine ⟨rfl, fun x i => ?_⟩
  rfl

/-- The labelled factors before embedding into the linear dual group. -/
abbrev UnitaryDualBlocks := (c.Blocks ℂ × c.Blocks ℂ) × ComplexGL (SplitBC.size b (n - c.last))

namespace UnitaryMatrix

/-- The ambient signs, restricted to the first copy of the GL slots. -/
def signs : Matrix (Cell c) (Cell c) ℂ :=
  Matrix.diagonal fun s => (-1 : ℂ) ^ (blockPos b c s.1 s.2).val

theorem signs_sq : signs b c * signs b c = 1 := by
  rw [signs, Matrix.diagonal_mul_diagonal]
  simp [neg_one_pow_sq, Matrix.diagonal_one]

def opposite (a : c.Blocks ℂ) : Matrix (Cell c) (Cell c) ℂ :=
  signs b c * (cellMatrix c a⁻¹)ᵀ * signs b c

theorem opposite_apply (a : c.Blocks ℂ) (s t : Cell c) :
    opposite b c a s t = (-1 : ℂ) ^ (blockPos b c s.1 s.2).val * cellMatrix c a⁻¹ t s *
      (-1 : ℂ) ^ (blockPos b c t.1 t.2).val := by
  rw [opposite, signs, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]

theorem opposite_mul (a a' : c.Blocks ℂ) :
    opposite b c (a * a') = opposite b c a * opposite b c a' := by
  simp only [opposite, mul_inv_rev, cellMatrix_mul, Matrix.transpose_mul]
  rw [mul_assoc _ (signs b c) (_ * signs b c), ← mul_assoc (signs b c) (_ * _) _,
    ← mul_assoc (signs b c) (signs b c), signs_sq, one_mul]
  simp only [mul_assoc]

theorem opposite_one : opposite b c 1 = 1 := by
  simp [opposite, cellMatrix_one, signs_sq]

/-- Three groups of slots, with the dual GL blocks in reverse ambient order. -/
def entries (p : UnitaryDualBlocks b c) : Matrix (Coord b c) (Coord b c) ℂ :=
  Matrix.fromBlocks (cellMatrix c p.1.1) 0 0
    (Matrix.fromBlocks p.2.val 0 0 (opposite b c p.1.2))

def coord : UnitaryDualBlocks b c →* Matrix (Coord b c) (Coord b c) ℂ where
  toFun p := entries b c p
  map_one' := by
    simp only [entries, Prod.fst_one, Prod.snd_one, opposite_one, cellMatrix_one,
      Units.val_one, Matrix.fromBlocks_one]
  map_mul' p q := by
    simp only [entries, Prod.fst_mul, Prod.snd_mul, cellMatrix_mul, opposite_mul,
      Units.val_mul, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem entries_zero (p : UnitaryDualBlocks b c) {u v : Coord b c}
    (h : coordLabel c u ≠ coordLabel c v) : entries b c p u v = 0 := by
  rcases u with s | x | s <;> rcases v with t | y | t <;> simp only [coordLabel] at h
  · exact cellMatrix_apply_ne c _ fun he => h (by rw [he])
  · rfl
  · rfl
  · rfl
  · exact (h rfl).elim
  · rfl
  · rfl
  · rfl
  · change opposite b c p.1.2 s t = 0
    rw [opposite_apply, cellMatrix_apply_ne c _ (show t.1 ≠ s.1 from fun he => h (by rw [he])),
      mul_zero, zero_mul]

end UnitaryMatrix
open UnitaryMatrix

/-- Standard matrix of a labelled unitary dual Levi element. -/
def unitaryDualMatrix : UnitaryDualBlocks b c →* ComplexGL (SplitBC.size b n) :=
  (Units.map (Matrix.reindexAlgEquiv ℂ ℂ (cellEquiv c)).toRingEquiv.toMonoidHom).comp
    (UnitaryMatrix.coord b c).toHomUnits

theorem unitaryDualMatrix_val (p : UnitaryDualBlocks b c) :
    (unitaryDualMatrix b c p).val = Matrix.reindex (cellEquiv c) (cellEquiv c) (entries b c p) := rfl

theorem unitaryDualMatrix_apply (p : UnitaryDualBlocks b c) (u v : Coord b c) :
    (unitaryDualMatrix b c p).val (cellPos c u) (cellPos c v) = entries b c p u v := by
  rw [unitaryDualMatrix_val, Matrix.reindex_apply, Matrix.submatrix_apply,
    cellEquiv_symm_cellPos, cellEquiv_symm_cellPos]

theorem unitaryDualMatrix_block (p : UnitaryDualBlocks b c) (k : c.ends) (i j : Fin (c.width k)) :
    (unitaryDualMatrix b c p).val (blockPos b c k i) (blockPos b c k j) = (p.1.1 k).val i j :=
  (unitaryDualMatrix_apply b c p (.inl ⟨k,i⟩) (.inl ⟨k,j⟩)).trans (cellMatrix_apply_eq c _ k i j)

theorem unitaryDualMatrix_mid (p : UnitaryDualBlocks b c) (x y : Index b (n - c.last)) :
    (unitaryDualMatrix b c p).val (SplitBC.middlePos b c x) (SplitBC.middlePos b c y) = p.2.val x y :=
  unitaryDualMatrix_apply b c p (.inr (.inl x)) (.inr (.inl y))

theorem continuous_unitaryDualMatrix : Continuous (unitaryDualMatrix b c) := by
  have hv : Continuous fun p : UnitaryDualBlocks b c => (unitaryDualMatrix b c p).val := by
    simp only [unitaryDualMatrix_val, entries, opposite]
    refine Continuous.matrix_reindex ?_ _ _
    exact Continuous.matrix_fromBlocks
      ((continuous_cellMatrix c).comp (continuous_fst.comp continuous_fst))
      continuous_const continuous_const
      (Continuous.matrix_fromBlocks (Units.continuous_val.comp continuous_snd) continuous_const
        continuous_const ((continuous_const.mul ((continuous_cellMatrix c).comp
          (continuous_inv.comp (continuous_snd.comp continuous_fst))).matrix_transpose).mul
          continuous_const))
  refine Units.continuous_iff.mpr ⟨hv, ?_⟩
  have hf : (fun p => ((unitaryDualMatrix b c p)⁻¹).val) =
      (fun p => (unitaryDualMatrix b c p⁻¹).val) := by simp
  change Continuous (fun p => ((unitaryDualMatrix b c p)⁻¹).val)
  rw [hf]
  exact hv.comp continuous_inv

private theorem unitary_axis (i : Fin n) : weight .linear n i = axis i := by
  unfold weight
  erw [dite_eq_left i.isLt]

private theorem unitary_restrict {L : Levi .linear n} {i j : Fin n}
    (he : L.level i = L.level j) : restrict L (axis i) = restrict L (axis j) := by
  have aux (i j : Fin n) (h : i < j) (he : L.level i = L.level j) :
      restrict L (axis i) = restrict L (axis j) := by
    funext x
    rw [restrict_axis_apply, restrict_axis_apply]
    split
    · rename_i hx
      have h' := hx.2 (axis i - axis j) (Finset.mem_filter.mpr
        ⟨Coroot.positive_iff.mpr (.inl ⟨i, j, h, rfl⟩), by simp [sub_dotProduct, axis, he]⟩)
      simpa [sub_dotProduct, axis, sub_eq_zero] using h'
    · rfl
  rcases lt_trichotomy i j with h | rfl | h
  · exact aux _ _ h he
  · rfl
  · exact (aux _ _ h he.symm).symm

theorem unitaryDualMatrix_blocks (p : UnitaryDualBlocks b c) :
    Blocks (fun i => restrict (ClassicalTits.Unitary.level b c) (weight .linear (SplitBC.size b n) i))
      false (unitaryDualMatrix b c p).val := by
  change ∀ i j : Index b n, (unitaryDualMatrix b c p).val i j ≠ 0 →
    restrict (ClassicalTits.Unitary.level b c) (weight .linear (SplitBC.size b n) i) =
      restrict (ClassicalTits.Unitary.level b c) (weight .linear (SplitBC.size b n) j)
  intro i j hij
  rw [unitary_axis, unitary_axis]
  apply unitary_restrict
  change -cutLabel b c i = -cutLabel b c j
  apply congrArg Neg.neg
  obtain ⟨u, rfl⟩ := cellPos_surjective c (b := b) i
  obtain ⟨v, rfl⟩ := cellPos_surjective c (b := b) j
  rw [cutLabel_cellPos, cutLabel_cellPos]
  rw [unitaryDualMatrix_apply] at hij
  by_contra h
  exact hij (entries_zero b c p h)

/-- The nonidentity component exchanges the two GL coordinates and acts
through the smaller pinned automorphism on the residual dual group. -/
def unitaryExchange (p : UnitaryDualBlocks b c) : UnitaryDualBlocks b c :=
  ((p.1.2, p.1.1), theta _ p.2)

private theorem theta_entry {N : ℕ} (g : ComplexGL N) (i j : Fin N) :
    (theta N g).val i j = (-1 : ℂ) ^ i.val * (g⁻¹).val j.rev i.rev * (-1 : ℂ) ^ j.val := by
  rw [theta_matrix]
  exact twistGroup_unitary_apply (k := .linear) (n := N) g i j

private theorem sign_shift (k i j : ℕ) (z : ℂ) :
    (-1 : ℂ) ^ (k+i) * z * (-1 : ℂ) ^ (k+j) = (-1 : ℂ) ^ i * z * (-1 : ℂ) ^ j := by
  rw [pow_add, pow_add]
  linear_combination (-1 : ℂ) ^ i * z * (-1 : ℂ) ^ j * neg_one_pow_sq k

private theorem sign_rev {N : ℕ} (i j : Fin N) (z : ℂ) :
    (-1 : ℂ) ^ i.rev.val * z * (-1 : ℂ) ^ j.rev.val =
      (-1 : ℂ) ^ i.val * z * (-1 : ℂ) ^ j.val := by
  have h (x : Fin N) : (-1 : ℂ) ^ x.rev.val = (-1 : ℂ) ^ (N-1) * (-1 : ℂ) ^ x.val := by
    simpa only [Fin.rev_rev] using (neg_one_pow_rev x.rev).symm
  rw [h i, h j, ← pow_add, ← pow_add, sign_shift]

private theorem sign_cancel (i j : ℕ) (z : ℂ) :
    (-1 : ℂ)^i * ((-1 : ℂ)^j * z * (-1 : ℂ)^i) * (-1 : ℂ)^j = z := by
  calc
    _ = ((-1 : ℂ)^i * (-1 : ℂ)^i) * ((-1 : ℂ)^j * (-1 : ℂ)^j) * z := by ring
    _ = _ := by rw [neg_one_pow_sq, neg_one_pow_sq, one_mul, one_mul]

theorem theta_unitaryDualMatrix (p : UnitaryDualBlocks b c) :
    theta _ (unitaryDualMatrix b c p) = unitaryDualMatrix b c (unitaryExchange b c p) := by
  apply Units.ext
  ext i j
  obtain ⟨u, rfl⟩ := cellPos_surjective c (b := b) i
  obtain ⟨v, rfl⟩ := cellPos_surjective c (b := b) j
  rw [theta_entry, ← map_inv, ← cellPos_swap, ← cellPos_swap,
    unitaryDualMatrix_apply, unitaryDualMatrix_apply]
  rcases u with s | x | s <;> rcases v with t | y | t
  · change (-1 : ℂ) ^ (blockPos b c s.1 s.2).val * opposite b c (p.1.2)⁻¹ t s *
      (-1 : ℂ) ^ (blockPos b c t.1 t.2).val = cellMatrix c p.1.2 s t
    rw [opposite_apply, inv_inv, sign_cancel]
  · simp [cellSwap, entries]
  · simp [cellSwap, entries]
  · simp [cellSwap, entries]
  · change (-1 : ℂ) ^ (c.last + x.val) * (p.2⁻¹).val y.rev x.rev *
      (-1 : ℂ) ^ (c.last + y.val) = (theta _ p.2).val x y
    rw [theta_entry, sign_shift]
  · simp [cellSwap, entries]
  · simp [cellSwap, entries]
  · simp [cellSwap, entries]
  · change (-1 : ℂ) ^ (blockPos b c s.1 s.2).rev.val * cellMatrix c p.1.1⁻¹ t s *
      (-1 : ℂ) ^ (blockPos b c t.1 t.2).rev.val = opposite b c p.1.1 s t
    rw [sign_rev, opposite_apply]

theorem unitaryDualMatrix_injective : Function.Injective (unitaryDualMatrix b c) := by
  have left {p q : UnitaryDualBlocks b c} (h : unitaryDualMatrix b c p = unitaryDualMatrix b c q) :
      p.1.1 = q.1.1 := by
    funext k
    apply Units.ext
    ext i j
    rw [← unitaryDualMatrix_block b c p, h, unitaryDualMatrix_block]
  intro p q h
  have ht := congrArg (theta _) h
  rw [theta_unitaryDualMatrix, theta_unitaryDualMatrix] at ht
  refine Prod.ext (Prod.ext (left h) (left ht)) (Units.ext ?_)
  ext x y
  rw [← unitaryDualMatrix_mid b c p, h, unitaryDualMatrix_mid]

end Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint
