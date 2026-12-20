import Langlands.Covering.KazhdanPatterson.KPTraceSpinBlock
import Langlands.Covering.KazhdanPatterson.RealSLSpinCover
import Langlands.Covering.KazhdanPatterson.DeterminantInsertion
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # The spin inclusion above the determinant embedding -/

noncomputable section
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson
open Matrix Matrix.SpecialLinearGroup KPArchRadial
open Langlands.QuadraticForm.CliffordSpinLift
open Langlands.GeneralLinear (determinant)

variable {m : ℕ}
local notation "Spin" => (RealCliffordSpin m)
local notation "πₛ" => (realCliffordSpinProjection m)
local notation "Q" => (realSpinForm m)

/-- The spin projection regarded as a real invertible matrix. -/
def realSpinLinear (m : ℕ) : RealCliffordSpin m →* Langlands.GeneralLinear m ℝ :=
  toGL.comp ((realSOInclusion m).comp (realCliffordSpinProjection m))

theorem continuous_realSpinLinear (m : ℕ) : Continuous (realSpinLinear m) :=
  continuous_toGL.comp ((continuous_realSOInclusion m).comp (continuous_realCliffordSpinProjection m))

theorem realSpinLinear_val (s : Spin) : (realSpinLinear m s).val = (πₛ s).val := rfl

theorem realSpinLinear_det (s : Spin) : determinant (realSpinLinear m s) = 1 :=
  Units.ext (realSOInclusion m (πₛ s)).property

theorem realSpinProjection_scalar (m : ℕ) (a : rootsOfUnity 2 ℝ) :
    realCliffordSpinProjection m (realCliffordSpinScalar m a) = 1 := by
  rw [← MonoidHom.mem_ker, ← range_realCliffordSpinScalar]
  exact ⟨a,rfl⟩

theorem realSpinLinear_scalar (a : rootsOfUnity 2 ℝ) :
    realSpinLinear m (realCliffordSpinScalar m a) = 1 := by
  simp only [realSpinLinear, MonoidHom.comp_apply, realSpinProjection_scalar, map_one]

theorem realSpinBlock_scalar (a : rootsOfUnity 2 ℝ) :
    realSpinBlock (realCliffordSpinScalar m a) = realCliffordSpinScalar (m+1) a := by
  apply realSpin_ext
  · rw [realSpinBlock_unit, realCliffordSpinScalar, realCliffordSpinScalar,
      unit_scalar, unit_scalar, AlgHom.commutes]
  · rw [realSpinBlock_proj, realSpinProjection_scalar, realSpinProjection_scalar]
    exact realBlock_one

private def rotateSL (m : ℕ) : SpecialLinearGroup (Fin (m+1)) ℝ :=
  ⟨diagonal (fun i : Fin (m+1) => if i = Fin.last m then (-1 : ℝ)^m else 1) *
    (finRotate (m+1)).permMatrix ℝ, by
    rw [det_mul, det_diagonal, Fintype.prod_ite_eq', det_permutation, sign_finRotate]
    push_cast
    simp [← mul_pow]⟩

private theorem rotateSL_mul (s : Spin) :
    rotateSL m * realSOInclusion (m+1) (realCliffordSpinProjection (m+1) (realSpinBlock s)) =
      determinantEmbedding (realSpinLinear m s) * rotateSL m := by
  let w := finRotate (m+1)
  let d := fun i : Fin (m+1) => if i = Fin.last m then (-1 : ℝ)^m else 1
  apply Subtype.ext
  change (diagonal d * w.toPEquiv.toMatrix) * (realCliffordSpinProjection (m+1) (realSpinBlock s)).val =
    (determinantEmbedding (realSpinLinear m s)).val * (diagonal d * w.toPEquiv.toMatrix)
  rw [realSpinBlock_proj, Matrix.mul_assoc, PEquiv.toMatrix_toPEquiv_mul, ← Matrix.mul_assoc,
    PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  obtain ⟨j,rfl⟩ := w.surjective j
  rw [diagonal_mul, submatrix_apply, submatrix_apply, Equiv.symm_apply_apply, mul_diagonal]
  have hw (i : Fin m) : w i.castSucc = i.succ := finRotate_of_lt i.isLt
  have h₀ : w (Fin.last m) = 0 := finRotate_last
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [d, hw, h₀, realBlock, determinantEmbedding_last, realSpinLinear_det,
      (determinantEmbedding_cross _ _).1, (determinantEmbedding_cross _ _).2, realSpinLinear_val]

private def spinRotate (m : ℕ) : RealSLSpin (m+1) :=
  (realSLSpinProjection_surjective (m+1) (rotateSL m)).choose

/-- Spin inclusion in the special linear cover aligned with the last determinant coordinate. -/
def realSpinDeterminant (m : ℕ) : RealCliffordSpin m →* RealSLSpin (m+1) :=
  (MulAut.conj (spinRotate m)).toMonoidHom.comp ((realSLSpinInclude (m+1)).comp realSpinBlock)

theorem realSpinDeterminant_proj (s : Spin) :
    realSLSpinProjection (m+1) (realSpinDeterminant m s) = determinantEmbedding (realSpinLinear m s) := by
  have hr : realSLSpinProjection (m+1) (spinRotate m) = rotateSL m :=
    (realSLSpinProjection_surjective (m+1) (rotateSL m)).choose_spec
  change realSLSpinProjection (m+1) (spinRotate m * realSLSpinInclude _ (realSpinBlock s) *
    (spinRotate m)⁻¹) = _
  rw [map_mul, map_mul, map_inv, hr, realSLSpinProjection_include, rotateSL_mul, mul_inv_cancel_right]

theorem continuous_realSpinDeterminant (m : ℕ) : Continuous (realSpinDeterminant m) := by
  have hi : Continuous (realSLSpinInclude (m+1)) :=
    ((realSLRetraction (m+1)).includeCover (realCliffordSpinProjection (m+1))
      (realCliffordSpinProjection_isCoveringMap (m+1))).continuous
  exact (continuous_const.mul (hi.comp continuous_realSpinBlock)).mul continuous_const

theorem realSpinDeterminant_scalar (a : rootsOfUnity 2 ℝ) :
    realSpinDeterminant m (realCliffordSpinScalar m a) = realSLSpinScalar (m+1) a := by
  have hc := realSLSpinKernel_central (m+1) (realSLSpinKernelEquiv (m+1) a).property
  have he := (Subgroup.mem_center_iff.mp hc) (spinRotate m)
  change spinRotate m * realSLSpinInclude (m+1) (realSpinBlock (realCliffordSpinScalar m a)) *
    (spinRotate m)⁻¹ = _
  rw [realSpinBlock_scalar]
  change spinRotate m * (realSLSpinKernelEquiv (m+1) a).val * (spinRotate m)⁻¹ = _
  rw [he, mul_inv_cancel_right, realSLSpinKernelEquiv_val]

end Langlands.KazhdanPatterson
