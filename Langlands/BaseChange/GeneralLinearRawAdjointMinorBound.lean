import Langlands.BaseChange.GeneralLinearCompactTorusAdjointDiscriminant
import Langlands.BaseChange.GeneralLinearSchwartzWeights
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof

/-! # The projected adjoint minor in raw conjugator coordinates -/

noncomputable section

namespace Langlands.BaseChange

open Matrix
open scoped Classical

universe u

variable {F : Type u} [Field F] {n : ℕ}

private abbrev Position (n : ℕ) := Fin n × Fin n
local notation "Mat" => Matrix (Fin n) (Fin n) F
local notation "G" => GeneralLinear n F

private def matrixUnitRepresentation :
    Module.End F Mat ≃ₐ[F] Matrix (Position n) (Position n) F :=
  LinearMap.toMatrixAlgEquiv (Matrix.stdBasis F (Fin n) (Fin n))

private theorem matrixUnitRepresentation_apply (f : Module.End F Mat) (i j : Position n) :
    matrixUnitRepresentation f i j = f (Matrix.single j.1 j.2 1) i.1 i.2 := by
  have hrepr (X : Mat) :
      (Matrix.stdBasis F (Fin n) (Fin n)).repr X i = X i.1 i.2 := by
    obtain ⟨i, j⟩ := i
    simp [Matrix.stdBasis, Pi.basis_repr]
  change LinearMap.toMatrix _ _ f i j = _
  rw [LinearMap.toMatrix_apply, hrepr, Matrix.stdBasis_eq_single]

private def leftMultiplicationMatrix (k : G) : Matrix (Position n) (Position n) F :=
  matrixUnitRepresentation (LinearMap.mulLeft F k.val)

private def adjointDefectRawMatrix (t k : G) : Matrix (Position n) (Position n) F :=
  matrixUnitRepresentation ((adjointDefect (k⁻¹ * t * k)).comp (LinearMap.mulLeft F k⁻¹.val))

/-- Project the derivative in the raw conjugator directions to the strictly lower entries,
after translating its image to the identity. -/
def adjointDefectRawLowerMinor (t k : G) (e : LowerMatrixEntry n ↪ Position n) :
    Matrix (LowerMatrixEntry n) (LowerMatrixEntry n) F :=
  (adjointDefectRawMatrix t k).submatrix Subtype.val e

theorem adjointDefectRawLowerMinor_apply (t k : G) (e : LowerMatrixEntry n ↪ Position n)
    (i j : LowerMatrixEntry n) :
    adjointDefectRawLowerMinor t k e i j =
      adjointDefect (k⁻¹ * t * k) (k⁻¹.val * Matrix.single (e j).1 (e j).2 1)
        i.val.1 i.val.2 := by
  exact matrixUnitRepresentation_apply _ i.val (e j)

private theorem adjointDefectRawMatrix_mul (t k : G) :
    adjointDefectRawMatrix t k * leftMultiplicationMatrix k =
      adjointDefectMatrix (k⁻¹ * t * k) := by
  change matrixUnitRepresentation _ * matrixUnitRepresentation _ =
    matrixUnitRepresentation (adjointDefect (k⁻¹ * t * k))
  rw [← map_mul]
  congr 1
  ext X : 1
  change adjointDefect (k⁻¹ * t * k) (k⁻¹.val * (k.val * X)) =
    adjointDefect (k⁻¹ * t * k) X
  rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

private theorem exists_minor_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [LinearOrder κ] [Nonempty (ι ↪ κ)] (A : Matrix ι κ F) (B : Matrix κ ι F)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ e : ι ↪ κ, absF (B.submatrix e id).det ≤ C) :
    ∃ e : ι ↪ κ, absF (A * B).det ≤ C * absF (A.submatrix id e).det := by
  let m := Fintype.card ι
  let reindex := (Fintype.equivFin ι).symm
  let A' := A.submatrix reindex id
  let B' := B.submatrix id reindex
  have hdet : (A * B).det = (A' * B').det := by
    rw [← Matrix.det_submatrix_equiv_self reindex (A * B),
      Matrix.submatrix_mul A B reindex id reindex Function.bijective_id]
  let a (e : ι ↪ κ) := absF (A.submatrix id e).det
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  have hle (f : ι ↪ κ) : a f ≤ a e := by
    rw [← he]
    exact Finset.le_sup' a (Finset.mem_univ f)
  refine ⟨e, ?_⟩
  rw [hdet, Langlands.GeneralLinear.Spherical.det_rectangular_mul]
  refine residueNormalizedAbsoluteValue_sum_le _ _ (mul_nonneg hC (AbsoluteValue.nonneg _ _)) ?_
  intro s _
  let f : Fin m ↪ κ := (s.val.orderEmbOfFin s.property).toEmbedding
  let f' : ι ↪ κ := reindex.symm.toEmbedding.trans f
  have hA' : (A'.submatrix id f).det = (A.submatrix id f').det := by
    rw [← Matrix.det_submatrix_equiv_self reindex (A.submatrix id f')]
    congr 1
    exact Matrix.ext fun i j => by simp [A', f']
  have hB' : (B'.submatrix f id).det = (B.submatrix f' id).det := by
    rw [← Matrix.det_submatrix_equiv_self reindex (B.submatrix f' id)]
    congr 1
    exact Matrix.ext fun i j => by simp [B', f']
  change absF ((A'.submatrix id f).det * (B'.submatrix f id).det) ≤ C * a e
  rw [map_mul, hA', hB', mul_comm]
  exact mul_le_mul (hB f') (hle f') (AbsoluteValue.nonneg _ _) hC

private theorem continuous_leftMultiplicationMatrix :
    Continuous (leftMultiplicationMatrix : G → Matrix (Position n) (Position n) F) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  apply continuous_matrix
  intro i j
  simp only [leftMultiplicationMatrix, matrixUnitRepresentation_apply, LinearMap.mulLeft_apply]
  exact (Units.continuous_val.mul_const _).matrix_elem _ _

private theorem exists_uniform_mulLeft_minor_bound (K : Set G) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ∈ K, ∀ e f : LowerMatrixEntry n ↪ Position n,
      absF ((leftMultiplicationMatrix k).submatrix f e).det ≤ C := by
  let E := LowerMatrixEntry n ↪ Position n
  let : Nonempty E := ⟨⟨Subtype.val, Subtype.val_injective⟩⟩
  let a (k : G) (q : E × E) :=
    absF ((leftMultiplicationMatrix k).submatrix q.1 q.2).det
  let b (k : G) := Finset.univ.sup' Finset.univ_nonempty (a k)
  have hb : Continuous b := by
    apply Continuous.finset_sup'_apply
    intro q _
    apply (Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact continuous_leftMultiplicationMatrix.matrix_elem (q.1 i) (q.2 j)
  obtain ⟨B, hB⟩ := hK.bddAbove_image hb.continuousOn
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), fun k hk e f => ?_⟩
  exact (Finset.le_sup' (a k) (Finset.mem_univ (f, e))).trans
    ((hB (Set.mem_image_of_mem b hk)).trans (le_max_right _ _))

/-- Over compact parameter and conjugator sets, the square root of the discriminant is bounded
by a fixed multiple of a projected minor of the derivative in the raw conjugator entries. -/
def GeneralLinearRawAdjointMinorBoundStatement.{v} : Prop :=
  ∀ (F : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (T : WeylTorus F n)
    (S : Set T.val) (K : Set (GeneralLinear n F)), IsCompact S → IsCompact K →
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ S, ∀ k ∈ K, ∃ e : LowerMatrixEntry n ↪ Fin n × Fin n,
      Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant t.val)) ≤
        C * LocalField.residueNormalizedAbsoluteValue F (adjointDefectRawLowerMinor t.val k e).det

theorem generalLinearRawAdjointMinorBound : GeneralLinearRawAdjointMinorBoundStatement.{u} := by
  intro F _ _ _ _ n T S K hS hK
  let : Nonempty (LowerMatrixEntry n ↪ Position n) := ⟨⟨Subtype.val, Subtype.val_injective⟩⟩
  let : LinearOrder (Position n) := LinearOrder.lift' toLex toLex.injective
  obtain ⟨M, hM, hbound⟩ := generalLinearCompactTorusAdjointDiscriminant F n T S K hS hK
  obtain ⟨B, hB, hmul⟩ := exists_uniform_mulLeft_minor_bound K hK
  refine ⟨M * B, mul_pos hM hB, fun t ht k hk => ?_⟩
  obtain ⟨e, he⟩ := hbound t ht k hk
  let A := (adjointDefectRawMatrix t.val k).submatrix (Subtype.val : LowerMatrixEntry n → Position n) id
  let L := (leftMultiplicationMatrix k).submatrix id e
  have hprod : A * L = adjointDefectLowerMinor (k⁻¹ * t.val * k) e := by
    change ((adjointDefectRawMatrix t.val k).submatrix Subtype.val id) *
      (leftMultiplicationMatrix k).submatrix id e =
        adjointDefectLowerMinor (k⁻¹ * t.val * k) e
    rw [← Matrix.submatrix_mul _ _ Subtype.val id _ Function.bijective_id,
      adjointDefectRawMatrix_mul]
    rfl
  obtain ⟨f, hf⟩ := exists_minor_bound A L hB.le fun f => hmul k hk e f
  refine ⟨f, he.trans ?_⟩
  rw [mul_assoc M B, ← hprod]
  exact mul_le_mul_of_nonneg_left hf hM.le

end Langlands.BaseChange
