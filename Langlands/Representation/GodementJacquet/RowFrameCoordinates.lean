import Langlands.LinearAlgebra.TriangularUnitary
import Langlands.Representation.GodementJacquet.RowGramCutoff
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Coordinates on the open set of full-rank lower row frames -/

noncomputable section

set_option autoImplicit false

open Matrix Set
open scoped ComplexOrder ContDiff Matrix.Norms.Elementwise Matrix

namespace Langlands.GodementJacquet

variable {K : Type*} [RCLike K] {a b : ℕ}

local notation "Sq" => Matrix (Fin (a + b)) (Fin (a + b)) K
local notation "Rect" => Matrix (Fin b) (Fin (a + b)) K

/-- The last `b` rows of a square matrix with consecutive block sizes `a, b`. -/
def trailingBlockRows (g : Sq) : Rect := g.submatrix (Fin.natAdd a) id

@[simp]
theorem trailingBlockRows_mul (g h : Sq) :
    trailingBlockRows (g * h) = trailingBlockRows g * h := rfl

/-- Attach fixed leading rows to a variable lower row frame. -/
def appendBlockRows (T : Matrix (Fin a) (Fin (a + b)) K) (Y : Rect) : Sq :=
  Matrix.of (Fin.append (fun i j => T i j) (fun i j => Y i j))

omit [RCLike K] in
@[simp]
theorem trailingBlockRows_appendBlockRows (T : Matrix (Fin a) (Fin (a + b)) K)
    (Y : Rect) : trailingBlockRows (appendBlockRows T Y) = Y := by
  ext i j
  exact congrFun (Fin.append_right T Y i) j

theorem contDiff_appendBlockRows (T : Matrix (Fin a) (Fin (a + b)) K) :
    ContDiff ℝ ∞ (appendBlockRows T) := by
  apply contDiff_pi.2
  intro i
  induction i using Fin.addCases with
  | left i =>
    change ContDiff ℝ ∞ (fun Y : Rect =>
      Fin.append (fun i j => T i j) (fun i j => Y i j) (Fin.castAdd b i))
    simp only [Fin.append_left]
    exact contDiff_const
  | right i =>
    change ContDiff ℝ ∞ (fun Y : Rect =>
      Fin.append (fun i j => T i j) (fun i j => Y i j) (Fin.natAdd a i))
    simp only [Fin.append_right]
    exact contDiff_apply ℝ (fun _ : Fin b => Fin (a + b) → K) i

private theorem independent_of_gram_unit {Y : Rect} (hY : IsUnit (rectangularRowGram Y)) :
    LinearIndependent K Y.row := by
  apply Matrix.vecMul_injective_iff.mp
  intro x y heq
  apply Matrix.vecMul_injective_of_isUnit hY
  change x ᵥ* (Y * Yᴴ) = y ᵥ* (Y * Yᴴ)
  change x ᵥ* Y = y ᵥ* Y at heq
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, heq]

private theorem sumExtend_apply_inl {Y : Rect} (hY : LinearIndependent K Y.row) (i : Fin b) :
    (Module.Basis.sumExtend hY) (Sum.inl i) = Y.row i := by
  classical
  simp only [Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
  rfl

/-- Complete a frame with invertible Gram matrix to an invertible square matrix. -/
theorem exists_appendBlockRows_isUnit (Y : Rect) (hY : IsUnit (rectangularRowGram Y)) :
    ∃ T : Matrix (Fin a) (Fin (a + b)) K, IsUnit (appendBlockRows T Y) := by
  classical
  let h := independent_of_gram_unit hY
  let B := Module.Basis.sumExtend h
  let I := Module.Basis.sumExtendIndex h
  have : Finite (Fin b ⊕ I) := B.linearIndependent.finite
  have : Finite I := Finite.of_injective (Sum.inr : I → Fin b ⊕ I) Sum.inr_injective
  let : Fintype I := Fintype.ofFinite I
  have hcard : b + Fintype.card I = a + b := by
    have hb := Module.finrank_eq_card_basis B
    rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin] at hb
    exact hb.symm
  let e : Fin a ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
  let d : Fin (a + b) ≃ Fin b ⊕ I :=
    finSumFinEquiv.symm.trans (Equiv.sumComm (Fin a) (Fin b) |>.trans
      (Equiv.sumCongr (Equiv.refl (Fin b)) e))
  let T : Matrix (Fin a) (Fin (a + b)) K := Matrix.of (fun i => B (Sum.inr (e i)))
  refine ⟨T, Matrix.linearIndependent_row_iff_isUnit.mp ?_⟩
  have heq : (appendBlockRows T Y).row = B ∘ d := by
    funext j
    change Fin.append (fun i j => T i j) (fun i j => Y i j) j = B (d j)
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      have hd : d (Fin.castAdd b j) = Sum.inr (e j) := by
        simp [d, Equiv.trans_apply]
      rw [hd]
      rfl
    | right j =>
      rw [Fin.append_right]
      have hd : d (Fin.natAdd a j) = Sum.inl j := by
        simp [d, Equiv.trans_apply]
      rw [hd]
      exact (sumExtend_apply_inl h j).symm
  rw [heq]
  exact B.linearIndependent.comp d d.injective

theorem isUnit_gram_trailingBlockRows (g : Sq) (hg : IsUnit g) :
    IsUnit (rectangularRowGram (trailingBlockRows (b := b) g)) := by
  let e : Fin b ↪ Fin (a + b) := ⟨Fin.natAdd a, Fin.natAdd_injective b a⟩
  have h : LinearIndependent K (trailingBlockRows (b := b) g).row :=
    (Matrix.linearIndependent_rows_of_isUnit hg).comp e e.injective
  exact (Matrix.PosDef.mul_conjTranspose_self _ (Matrix.vecMul_injective_iff.mpr h)).isUnit

private theorem trailingBlockRows_mul_upper (g k : Sq) (hg : g.IsUpperTriangular) :
    trailingBlockRows (g * k) =
      g.submatrix (Fin.natAdd a) (Fin.natAdd a) * trailingBlockRows k := by
  ext i j
  simp only [trailingBlockRows, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have hzero (l : Fin a) : g (Fin.natAdd a i) (Fin.castAdd b l) = 0 := by
    apply hg
    change l.val < a + i.val
    omega
  simp [hzero]

/-- Every full-rank frame is an invertible left multiple of the trailing rows of a unitary matrix. -/
theorem exists_trailingBlockRows_unitary (Y : Rect) (hY : IsUnit (rectangularRowGram Y)) :
    ∃ A : (Matrix (Fin b) (Fin b) K)ˣ, ∃ k : Sq,
      k * kᴴ = 1 ∧ Y = A.val * trailingBlockRows k := by
  obtain ⟨T, hT⟩ := exists_appendBlockRows_isUnit Y hY
  obtain ⟨p, k, hp, hpu, hk, he⟩ :=
    Langlands.LinearAlgebra.TriangularUnitary.exists_upperTriangular_mul_unitary _ hT
  let q := p.submatrix (Fin.natAdd a) (Fin.natAdd a)
  have hq : q.IsUpperTriangular := fun _ _ hlt => hp (by simpa using hlt)
  have hqu : IsUnit q := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    intro hq0
    have hp0 := (Matrix.isUnit_iff_isUnit_det _).mp hpu
    have hd := hp.det_ne_zero_iff.mp hp0.ne_zero
    exact (hq.det_ne_zero_iff.mpr (fun i => hd (Fin.natAdd a i))) hq0
  refine ⟨hqu.unit, k, ?_, ?_⟩
  · simpa only [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hk
  · rw [IsUnit.unit_spec, ← trailingBlockRows_mul_upper p k hp, ← he,
      trailingBlockRows_appendBlockRows]

/-- The lower row projection has local smooth sections and its unitary orbit meets each
full-rank frame after an invertible change of row basis. -/
def RowFrameCoordinatesFor (K : Type*) [RCLike K] : Prop :=
  ∀ (a b : ℕ) (Y : Matrix (Fin b) (Fin (a + b)) K), IsUnit (rectangularRowGram Y) →
    (∃ (U : Set (Matrix (Fin b) (Fin (a + b)) K))
       (s : Matrix (Fin b) (Fin (a + b)) K → Matrix (Fin (a + b)) (Fin (a + b)) K),
       IsOpen U ∧ Y ∈ U ∧ ContDiff ℝ ∞ s ∧
       ∀ Z ∈ U, IsUnit (s Z) ∧ trailingBlockRows (a := a) (s Z) = Z) ∧
    ∃ (A : (Matrix (Fin b) (Fin b) K)ˣ) (k : Matrix (Fin (a + b)) (Fin (a + b)) K),
      k * kᴴ = 1 ∧ Y = A.val * trailingBlockRows k

theorem rowFrameCoordinates : RowFrameCoordinatesFor K := by
  intro a b Y hY
  refine ⟨?_, exists_trailingBlockRows_unitary Y hY⟩
  obtain ⟨T, hT⟩ := exists_appendBlockRows_isUnit Y hY
  refine ⟨{Z | IsUnit (appendBlockRows T Z)}, appendBlockRows T, ?_, hT,
    contDiff_appendBlockRows T, fun Z hZ => ⟨hZ, trailingBlockRows_appendBlockRows T Z⟩⟩
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact isClosed_singleton.isOpen_compl.preimage (contDiff_appendBlockRows T).continuous.matrix_det

end Langlands.GodementJacquet
