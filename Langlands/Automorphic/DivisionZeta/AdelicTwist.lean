import Langlands.Automorphic.DivisionZeta.TraceCoordinates
import Langlands.Algebra.ReducedNormRegular
import Langlands.Global.AdelicDivisionPositiveCentre
import Langlands.Global.RankinSelberg.UnequalAnalyticPoints

/-! # The translation matrices for the division-algebra theta series -/

noncomputable section

set_option maxHeartbeats 800000

open CategoryTheory
open scoped CategoryTheory.MonObj Classical Matrix NNReal TensorProduct

namespace Langlands.Automorphic.DivisionZeta

open CentralSimple Global GroupScheme
open Langlands.Automorphic.CuspidalL2
open Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A]
  [FiniteDimensional F A]

local notation "R" => Adeles F
local notation "B" => AdelicAlgebra F A
local notation "d" => Module.finrank F A
local notation "b" => Module.finBasis F A
local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "GL" => GroupScheme.GeneralLinear.groupScheme (Fin d) (CommRingCat.of F)
local notation "c" => Module.Basis.baseChange R (Module.finBasis F A)
local notation "Mat" => Matrix (Fin d) (Fin d) R
local notation "ι" => Langlands.GeneralLinear.inverseTranspose d R
local notation "ρ" => FiniteAlgebraUnits.rightRegularRepresentation (Module.finBasis F A)

/-- The adelic inverse-right-regular representation in scalar coordinates. -/
def adelicRightRegular : AdelicGroupPoints F G →ₜ* AdelicGL F d :=
  (ContinuousMonoidHom.toContinuousMonoidHom (GeneralLinearGroupPoints.adelicHomeomorph F d)).comp
    (AdelicGroupPoints.map F G GL ρ)

theorem adelicRightRegular_apply (g : AdelicGroupPoints F G) :
    adelicRightRegular F A g =
      GeneralLinearGroupPoints.adelicHomeomorph F d (AdelicGroupPoints.map F G GL ρ g) := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
@[simp] theorem adelicRightRegular_val (g : AdelicGroupPoints F G) :
    (adelicRightRegular F A g : Mat) =
      FiniteAlgebraUnits.rightMulMatrix (b) R (↑((adelicUnitEquiv F A g)⁻¹) : B) := by
  rw [adelicRightRegular_apply]
  exact congrArg (fun m : AdelicGL F d => (m : Mat))
    (FiniteAlgebraUnits.affineMatrix_rightRegularRepresentation (b) (CommAlgCat.of F R) g)

private theorem row_mul_transpose_apply (z : B) (M : Mat) (i : Fin 1) :
    (rowCoordinates F A z * Mᵀ) i = M *ᵥ (c).repr z := by
  funext j
  change (rowCoordinates F A z i ᵥ* Mᵀ) j = _
  rw [Matrix.vecMul_transpose]
  rfl

private theorem right_action (g : AdelicGroupPoints F G) (z : B) :
    rowCoordinates F A z * (ι (adelicRightRegular F A g) : Mat) =
      rowCoordinates F A (z * (adelicUnitEquiv F A g : B)) := by
  apply Matrix.ext
  intro i j
  rw [inverseTranspose_val, ← map_inv, adelicRightRegular_val, map_inv, inv_inv]
  exact (congrFun (row_mul_transpose_apply F A z _ i) j).trans
    (congrFun (FiniteAlgebraUnits.rightMulMatrix_mulVec_repr (b) R _ z) j)

/-- The value of an adelic group point as an element of the algebra, in row coordinates. -/
theorem continuous_adelicUnit_row :
    Continuous (fun g : AdelicGroupPoints F G => rowCoordinates F A (adelicUnitEquiv F A g : B)) := by
  have h (g : AdelicGroupPoints F G) :
      rowCoordinates F A 1 * (ι (adelicRightRegular F A g) : Mat) =
        rowCoordinates F A (adelicUnitEquiv F A g : B) := by
    rw [right_action F A, one_mul]
  simp_rw [← h]
  exact continuous_const.matrix_mul (Units.continuous_val.comp
    ((Langlands.GeneralLinear.continuous_inverseTranspose d R).comp
      (adelicRightRegular F A).continuous))

private theorem row_basis (i : Fin 1) (j k : Fin d) :
    rowCoordinates F A (c j) i k = if j = k then 1 else 0 := by
  change ((c).repr (c j)) k = _
  rw [Module.Basis.repr_self, Finsupp.single_apply]

private theorem row_mul_ext {M N : Mat}
    (h : ∀ z : B, rowCoordinates F A z * M = rowCoordinates F A z * N) : M = N := by
  apply Matrix.ext
  intro i j
  have hj := congrArg (fun v : RowVector F d => v 0 j) (h (c i))
  simpa only [Matrix.mul_apply, row_basis, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] using hj

variable [Algebra.IsCentral F A] [IsSimpleRing A]

/-- The positive reduced-norm character takes strictly positive real values. -/
theorem reducedNormAbs_pos (g : AdelicGroupPoints F G) : 0 < reducedNormAbs F A g :=
  IdeleAbsoluteValue.full_pos F _

theorem reducedNormAbs_mul (g h : AdelicGroupPoints F G) :
    reducedNormAbs F A (g * h) = reducedNormAbs F A g * reducedNormAbs F A h := by
  simp only [reducedNormAbs, map_mul, Units.val_mul, NNReal.coe_mul]

theorem reducedNormAbs_inv (g : AdelicGroupPoints F G) :
    reducedNormAbs F A g⁻¹ = (reducedNormAbs F A g)⁻¹ := by
  simp only [reducedNormAbs, map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv]

variable [Nontrivial A]
  (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)

local notation "C" => adelicTraceGram F A hdiv

private theorem trace_mul_basis (x : B) (j : Fin d) :
    adelicReducedTrace F A (x * c j) = (rowCoordinates F A x * (C : Mat)) 0 j := by
  rw [adelicReducedTrace_mul F A hdiv (c j) x]
  simp only [row_basis, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem gram_entry (i j : Fin d) :
    (C : Mat) i j = adelicReducedTrace F A (c i * c j) := by
  simp only [adelicTraceGram_apply, Module.Basis.baseChange_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, adelicReducedTrace_tmul]

private theorem gram_symm (i j : Fin d) : (C : Mat) i j = (C : Mat) j i := by
  rw [gram_entry F A hdiv i j, gram_entry F A hdiv j i, adelicReducedTrace_mul_comm]

private theorem left_mul_gram (a : B) :
    (Algebra.leftMulMatrix c a)ᵀ * (C : Mat) =
      (C : Mat) * FiniteAlgebraUnits.rightMulMatrix (b) R a := by
  apply Matrix.ext
  intro i j
  calc
    _ = adelicReducedTrace F A ((a * c i) * c j) := by
      rw [trace_mul_basis F A hdiv]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Algebra.leftMulMatrix_eq_repr_mul,
        rowCoordinates_apply]
    _ = adelicReducedTrace F A ((c j * a) * c i) := by
      rw [adelicReducedTrace_mul_comm F A (a * c i), ← mul_assoc]
    _ = _ := by
      rw [trace_mul_basis F A hdiv]
      simp only [Matrix.mul_apply, FiniteAlgebraUnits.rightMulMatrix_apply, rowCoordinates_apply]
      exact Finset.sum_congr rfl fun k _ => by
        rw [gram_symm F A hdiv k i]
        exact mul_comm _ _

private theorem leftRegularTranspose_val (g : AdelicGroupPoints F G) :
    (↑(C * adelicRightRegular F A g * C⁻¹) : Mat) =
      (Algebra.leftMulMatrix c (↑((adelicUnitEquiv F A g)⁻¹) : B))ᵀ := by
  rw [Units.val_mul, Units.val_mul, adelicRightRegular_val, ← left_mul_gram F A hdiv,
    Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

private theorem left_action (g : AdelicGroupPoints F G) (z : B) :
    rowCoordinates F A z * (↑(C * adelicRightRegular F A g * C⁻¹) : Mat) =
      rowCoordinates F A ((↑((adelicUnitEquiv F A g)⁻¹) : B) * z) := by
  apply Matrix.ext
  intro i j
  rw [leftRegularTranspose_val F A hdiv]
  exact (congrFun (row_mul_transpose_apply F A z _ i) j).trans
    (congrFun (Algebra.leftMulMatrix_mulVec_repr c _ z) j)

/-- The row matrix of multiplication by `x⁻¹` on the left and `y` on the right. -/
def adelicTwist (x y : AdelicGroupPoints F G) : AdelicGL F d :=
  C * adelicRightRegular F A x * C⁻¹ * ι (adelicRightRegular F A y)

theorem continuous_adelicTwist :
    Continuous (fun p : AdelicGroupPoints F G × AdelicGroupPoints F G =>
      adelicTwist F A hdiv p.1 p.2) := by
  unfold adelicTwist
  have h := (adelicRightRegular F A).continuous
  exact ((continuous_const.mul (h.comp continuous_fst)).mul continuous_const).mul
    ((Langlands.GeneralLinear.continuous_inverseTranspose d R).comp (h.comp continuous_snd))

/-- Translating an algebra element on the two sides corresponds to right matrix multiplication
of its coordinate row. -/
theorem row_adelicTwist (x y : AdelicGroupPoints F G) (z : B) :
    rowCoordinates F A z * (adelicTwist F A hdiv x y : Mat) =
      rowCoordinates F A ((↑((adelicUnitEquiv F A x)⁻¹) : B) * z * (adelicUnitEquiv F A y : B)) := by
  rw [adelicTwist, Units.val_mul, ← Matrix.mul_assoc, left_action F A hdiv, right_action F A]

private theorem left_right_commute (x y : AdelicGroupPoints F G) :
    Commute (C * adelicRightRegular F A y * C⁻¹) (ι (adelicRightRegular F A x)) := by
  apply Units.ext
  change (↑(C * adelicRightRegular F A y * C⁻¹) : Mat) * (ι (adelicRightRegular F A x) : Mat) =
    (ι (adelicRightRegular F A x) : Mat) * (↑(C * adelicRightRegular F A y * C⁻¹) : Mat)
  apply row_mul_ext F A
  intro z
  simp only [← Matrix.mul_assoc, left_action F A hdiv, right_action F A]
  rw [mul_assoc]

private theorem inverseTranspose_gram : ι C = C⁻¹ := by
  have h : ι C⁻¹ = C := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    rw [inverseTranspose_val, inv_inv, Matrix.transpose_apply, gram_symm F A hdiv j i]
  exact (congrArg ι h.symm).trans
    (Langlands.GeneralLinear.inverseTranspose_involutive d R C⁻¹)

/-- Under the trace pairing the inverse adjoint of the two translations switches their
positions, with the Gram matrix converting to the row Fourier coordinates. -/
theorem adelicTwist_swap (x y : AdelicGroupPoints F G) :
    adelicTwist F A hdiv y x * C = C * ι (adelicTwist F A hdiv x y) := by
  unfold adelicTwist
  rw [(left_right_commute F A hdiv x y).eq]
  simp only [map_mul, map_inv, inverseTranspose_gram F A hdiv, inv_inv,
    Langlands.GeneralLinear.inverseTranspose_involutive]
  simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [← mul_assoc C C⁻¹, mul_inv_cancel, one_mul]

include hdiv in
private theorem det_rightMulMatrix (a : B) :
    (FiniteAlgebraUnits.rightMulMatrix (b) R a).det = Algebra.norm R a := by
  have h := congrArg Matrix.det (left_mul_gram F A hdiv a)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_comm _ (C : Mat).det] at h
  have hu : IsUnit (C : Mat).det := (C).isUnit.map Matrix.detMonoidHom
  rw [Algebra.norm_eq_matrix_det c]
  exact (hu.mul_left_cancel h).symm

include hdiv in
/-- The determinant norm of inverse-right multiplication is the negative reduced-degree
power of the idelic reduced norm. -/
theorem absDet_adelicRightRegular (g : AdelicGroupPoints F G) :
    absDet F d (adelicRightRegular F A g) = (reducedNormAbs F A g⁻¹) ^ reducedDegree F A := by
  have h : AdelicGL.determinant F d (adelicRightRegular F A g) =
      regularNormUnits (K := F) (A := A) R ((adelicUnitEquiv F A g)⁻¹) := by
    apply Units.ext
    change (↑(adelicRightRegular F A g) : Mat).det = Algebra.norm R _
    rw [adelicRightRegular_val, det_rightMulMatrix F A hdiv]
  rw [absDet, h, regularNormUnits_eq_pow]
  simp only [reducedNormAbs, MonoidHom.pow_apply, ← map_inv (adelicUnitEquiv F A),
    map_pow, Units.val_pow_eq_pow_val, NNReal.coe_pow]

/-- The additive determinant is the reduced-degree power of the ratio of the two norm
characters. -/
theorem absDet_adelicTwist (x y : AdelicGroupPoints F G) :
    absDet F d (adelicTwist F A hdiv x y) =
      (reducedNormAbs F A x⁻¹) ^ reducedDegree F A * (reducedNormAbs F A y) ^ reducedDegree F A := by
  have hC : absDet F d C = 1 := absDet_rational F d _
  have hC' : absDet F d C⁻¹ = 1 := by
    have h := absDet_mul F d C C⁻¹
    simpa only [hC, mul_inv_cancel, absDet_one, one_mul] using h.symm
  have hι (M : AdelicGL F d) : absDet F d (ι M) = absDet F d M⁻¹ := by
    simp only [absDet, UnequalAnalytic.determinant_inverseTranspose, map_inv]
  simp only [adelicTwist, absDet_mul, hC, hC', one_mul, mul_one, hι,
    ← map_inv (adelicRightRegular F A), absDet_adelicRightRegular F A hdiv, inv_inv]

end Langlands.Automorphic.DivisionZeta
