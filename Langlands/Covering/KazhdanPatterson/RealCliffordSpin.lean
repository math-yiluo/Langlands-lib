import Langlands.KTheory.ArchimedeanHilbertSymbol
import Langlands.LinearAlgebra.CliffordPlaneInvolution
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Real.Sqrt

/-! # The real Euclidean Clifford spin extension of the special orthogonal group -/

namespace Langlands.KazhdanPatterson

open Matrix (specialOrthogonalGroup)
open CliffordAlgebra
open Langlands.QuadraticForm (CliffordSpinLift cliffordOrthogonalBasis exists_cliffordSpinLift_iff
  exists_even_reflectionWord reflectionWordValue)
open scoped BigOperators

noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
attribute [local instance] starRingOfComm

variable (m : ℕ)

/-- The real quadratic form with the identity as its associated symmetric matrix. -/
def realSpinForm : QuadraticForm ℝ (Fin m → ℝ) := (1 : Matrix (Fin m) (Fin m) ℝ).toQuadraticForm'

local notation "Q" => (realSpinForm m)
local notation "V" => (Fin m → ℝ)
local notation "B" => (Pi.basisFun ℝ (Fin m))

private theorem realSpinForm_apply (x : V) : Q x = dotProduct x x := by
  simp [realSpinForm, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']

private theorem realSpinForm_associated : (Q).associated = Matrix.toLinearMap₂' ℝ (1 : Matrix (Fin m) (Fin m) ℝ) := by
  unfold realSpinForm Matrix.toQuadraticForm'
  apply QuadraticMap.associated_left_inverse
  intro x y
  simp only [Matrix.toLinearMap₂'_apply', Matrix.one_mulVec]
  exact dotProduct_comm _ _

private theorem realSpinForm_toMatrix : (Q).toMatrix' = 1 := by
  rw [QuadraticForm.toMatrix', realSpinForm_associated]
  exact (LinearMap.toMatrix₂' ℝ).apply_symm_apply _

private theorem realSpinForm_posDef : (Q).PosDef := by
  intro x hx
  rw [realSpinForm_apply, dotProduct]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg (x i))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- The Euclidean form has nondegenerate polar pairing. -/
theorem realSpinForm_nondegenerate : (Q).polarBilin.Nondegenerate := by
  have h (x : V) (hzero : (Q).polarBilin x x = 0) : x = 0 := by
    by_contra hne
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul] at hzero
    have hp := realSpinForm_posDef m x hne
    linarith
  exact ⟨fun x hx => h x (hx x), fun x hx => h x (hx x)⟩

/-- Basis coordinate vectors have square length one. -/
theorem realSpinForm_basis (i : Fin m) : Q (B i) = 1 := by
  rw [realSpinForm_apply]
  simp [Pi.basisFun_apply]

/-- Different coordinate vectors are perpendicular. -/
theorem realSpinForm_basis_orthogonal (i j : Fin m) (hij : i ≠ j) :
    QuadraticMap.polar Q (B i) (B j) = 0 := by
  unfold realSpinForm Matrix.toQuadraticForm'
  simp only [LinearMap.BilinMap.polar_toQuadraticMap, Matrix.toLinearMap₂'_apply', Matrix.one_mulVec,
    Pi.basisFun_apply]
  simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)]

/-- The real spin group in Clifford coordinates. -/
abbrev RealCliffordSpin := CliffordSpinLift Q

local notation "Spin" => (RealCliffordSpin m)
local notation "SO" => (specialOrthogonalGroup (Fin m) ℝ)

/-- The projection records the matrix of the Clifford vector action. -/
noncomputable def realCliffordSpinProjection : Spin →* SO where
  toFun s := by
    let f := (CliffordSpinLift.vectorAction Q s).toLinearMap
    let A := LinearMap.toMatrix' f
    have hQ : (Q).comp f = Q := QuadraticMap.ext (CliffordSpinLift.vectorAction_preserves Q s)
    have hA : A.transpose * A = 1 := by
      have h := congrArg QuadraticForm.toMatrix' hQ
      rw [QuadraticForm.toMatrix'_comp, realSpinForm_toMatrix, Matrix.mul_one] at h
      exact h
    have hd : A.det = 1 := by
      rw [LinearMap.det_toMatrix']
      simpa only [LinearEquiv.coe_det, Units.val_one, f] using
        congrArg Units.val (CliffordSpinLift.det_vectorAction Q s)
    exact ⟨A, Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mpr hA, hd⟩⟩
  map_one' := by
    apply Subtype.ext
    change LinearMap.toMatrix' LinearMap.id = (1 : Matrix (Fin m) (Fin m) ℝ)
    exact LinearMap.toMatrix'_id
  map_mul' s t := by
    apply Subtype.ext
    change LinearMap.toMatrix' ((CliffordSpinLift.vectorAction Q (s * t)).toLinearMap) = _
    rw [map_mul]
    exact LinearMap.toMatrix'_comp _ _

@[simp]
theorem realCliffordSpinProjection_val (s : Spin) :
    (realCliffordSpinProjection m s).val = LinearMap.toMatrix' ((CliffordSpinLift.vectorAction Q s).toLinearMap) := rfl

/-- The linear equivalence of a special orthogonal matrix, viewed as an isometry. -/
noncomputable def realSOIsometry (k : SO) : (Q).IsometryEquiv Q := by
  let e := Matrix.UnitaryGroup.toLinearEquiv ⟨k.val, (Matrix.mem_specialOrthogonalGroup_iff.mp k.property).1⟩
  refine { toLinearEquiv := e, map_app' := ?_ }
  intro v
  have he : (LinearMap.toMatrix' e.toLinearMap) = k.val := LinearMap.toMatrix'_toLin' _
  have h : (Q).comp e.toLinearMap = Q := by
    have hmat : QuadraticForm.toMatrix' ((Q).comp e.toLinearMap) = (Q).toMatrix' := by
      rw [QuadraticForm.toMatrix'_comp, realSpinForm_toMatrix, Matrix.mul_one, he]
      exact (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp k.property).1
    have hassoc := (LinearMap.toMatrix₂' ℝ).injective hmat
    exact (QuadraticMap.toQuadraticMap_associated ℝ ((Q).comp e.toLinearMap)).symm.trans
      ((congrArg LinearMap.BilinMap.toQuadraticMap hassoc).trans (QuadraticMap.toQuadraticMap_associated ℝ Q))
  exact DFunLike.congr_fun h v

@[simp]
theorem toMatrix_realSOIsometry (k : SO) : LinearMap.toMatrix' (realSOIsometry m k).toLinearEquiv.toLinearMap = k.val :=
  LinearMap.toMatrix'_toLin' _

/-- All special orthogonal matrices lift to the Euclidean Clifford spin group. -/
theorem realCliffordSpinProjection_surjective : Function.Surjective (realCliffordSpinProjection m) := by
  intro k
  let e := realSOIsometry m k
  have hd : e.toLinearEquiv.toLinearMap.det = 1 := by
    rw [← LinearMap.det_toMatrix', toMatrix_realSOIsometry]
    exact (Matrix.mem_specialOrthogonalGroup_iff.mp k.property).2
  obtain ⟨l, hl, he⟩ := exists_even_reflectionWord Q (realSpinForm_nondegenerate m) e hd
  have hp : 0 ≤ reflectionWordValue Q l := by
    clear hl he
    unfold reflectionWordValue
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      have hne : a.val ≠ 0 := fun he => a.property (he ▸ map_zero Q)
      exact mul_nonneg (realSpinForm_posDef m a.val hne).le ih
  obtain ⟨s, hs⟩ := (exists_cliffordSpinLift_iff Q (realSpinForm_nondegenerate m) l hl).mpr
    ⟨Real.sqrt _, (Real.sq_sqrt hp).symm⟩
  refine ⟨s, Subtype.ext ?_⟩
  rw [realCliffordSpinProjection_val, hs, he, toMatrix_realSOIsometry]

/-- The signs acting by scalar Clifford units. -/
def realCliffordSpinScalar : rootsOfUnity 2 ℝ →* Spin := CliffordSpinLift.scalar Q

private theorem cliffordScalar_injective : Function.Injective (algebraMap ℝ (CliffordAlgebra Q)) := by
  intro a b h
  have he := congrArg (CliffordAlgebra.equivExterior Q) h
  change changeForm changeForm.associated_neg_proof (algebraMap ℝ (CliffordAlgebra Q) a) =
    changeForm changeForm.associated_neg_proof (algebraMap ℝ (CliffordAlgebra Q) b) at he
  rw [changeForm_algebraMap, changeForm_algebraMap] at he
  exact (ExteriorAlgebra.algebraMap_leftInverse V).injective he

/-- The two scalar lifts have distinct Clifford units. -/
theorem realCliffordSpinScalar_injective : Function.Injective (realCliffordSpinScalar m) := by
  intro a b h
  apply Subtype.ext
  apply Units.ext
  apply cliffordScalar_injective m
  exact congrArg (fun s : Spin => (CliffordSpinLift.unit Q s : CliffordAlgebra Q)) h

/-- The kernel of the projection is exactly the scalar sign group. -/
theorem range_realCliffordSpinScalar : (realCliffordSpinScalar m).range = (realCliffordSpinProjection m).ker := by
  ext s
  constructor
  · rintro ⟨a, rfl⟩
    change realCliffordSpinProjection m (realCliffordSpinScalar m a) = 1
    apply Subtype.ext
    rw [realCliffordSpinProjection_val]
    change LinearMap.toMatrix' (CliffordSpinLift.vectorAction Q (CliffordSpinLift.scalar Q a)).toLinearMap = 1
    rw [CliffordSpinLift.vectorAction_scalar]
    exact LinearMap.toMatrix'_id
  · intro hs
    have h := congrArg Subtype.val (MonoidHom.mem_ker.mp hs)
    rw [realCliffordSpinProjection_val] at h
    apply CliffordSpinLift.exists_scalar_of_vectorAction_eq_one Q B (fun i => by rw [realSpinForm_basis]; exact isUnit_one)
      (realSpinForm_basis_orthogonal m)
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.toMatrix'.injective
    exact h.trans LinearMap.toMatrix'_id.symm

/-- The scalar sign kernel is central. -/
theorem realCliffordSpinKernel_central : (realCliffordSpinProjection m).ker ≤ Subgroup.center Spin := by
  rw [← range_realCliffordSpinScalar]
  rintro _ ⟨a, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact (Algebra.commutes ((a : ℝˣ) : ℝ) (CliffordSpinLift.unit Q x : CliffordAlgebra Q)).symm
  · change CliffordSpinLift.vectorAction Q x * CliffordSpinLift.vectorAction Q (CliffordSpinLift.scalar Q a) =
      CliffordSpinLift.vectorAction Q (CliffordSpinLift.scalar Q a) * CliffordSpinLift.vectorAction Q x
    rw [CliffordSpinLift.vectorAction_scalar, one_mul, mul_one]

/-- A Clifford lift of a coordinate-plane half-turn has square the nontrivial scalar sign. -/
theorem realCliffordSpin_sq_eq_scalar_of_plane_involution (s : Spin)
    (h₂ : ∀ v, CliffordSpinLift.vectorAction Q s (CliffordSpinLift.vectorAction Q s v) = v)
    (hne : ∃ v, CliffordSpinLift.vectorAction Q s v ≠ v)
    (hrank : Module.finrank ℝ
      (LinearMap.range ((CliffordSpinLift.vectorAction Q s).toLinearMap - LinearMap.id)) ≤ 2) :
    s ^ 2 = realCliffordSpinScalar m KTheory.realQuadraticNegOne := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (CliffordSpinLift.unit Q (s ^ 2) : CliffordAlgebra Q) =
      (CliffordSpinLift.unit Q (CliffordSpinLift.scalar Q KTheory.realQuadraticNegOne) : CliffordAlgebra Q)
    rw [map_pow, Units.val_pow_eq_pow_val, pow_two,
      CliffordSpinLift.unit_mul_unit_eq_neg_one_of_involution Q (realSpinForm_nondegenerate m) s h₂ hne hrank,
      CliffordSpinLift.unit_scalar, KTheory.coe_realQuadraticNegOne, map_neg, map_one]
  · change CliffordSpinLift.vectorAction Q (s ^ 2) =
      CliffordSpinLift.vectorAction Q (CliffordSpinLift.scalar Q KTheory.realQuadraticNegOne)
    rw [map_pow, CliffordSpinLift.vectorAction_scalar, pow_two]
    exact LinearEquiv.ext h₂

end Langlands.KazhdanPatterson
