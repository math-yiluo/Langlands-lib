import Langlands.Covering.KazhdanPatterson.KPTraceRealFrames
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! # Real polar factors for the spin lift -/

noncomputable section
namespace Langlands.KazhdanPatterson.KPArchRadial

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℝ

/-- The right positive factor of a real matrix. -/
def realPolarPositive (H : M) : M := CFC.sqrt (Hᵀ * H)

/-- The orthogonal factor on invertible real matrices. -/
def realPolar (H : M) : M := H * (realPolarPositive H)⁻¹

theorem realPolarPositive_posDef {H : M} (h : IsUnit H) : (realPolarPositive H).PosDef := by
  have hu := (((isUnit_conjTranspose H).mpr h).mul h).isStrictlyPositive
    (posSemidef_conjTranspose_mul_self H).nonneg
  exact (hu.sqrt _).posDef

theorem continuous_realPolarPositive : Continuous (realPolarPositive (k := k)) := by
  exact CFC.continuousOn_sqrt.comp_continuous (continuous_id.matrix_transpose.mul continuous_id)
    fun H => (posSemidef_conjTranspose_mul_self H).nonneg

theorem continuous_realPolar {X : Type*} [TopologicalSpace X] {H : X → M}
    (hc : Continuous H) (h : ∀ x, IsUnit (H x)) : Continuous (fun x => realPolar (H x)) := by
  refine hc.mul (continuous_iff_continuousAt.mpr fun x => ?_)
  apply ContinuousAt.comp (f := fun x => realPolarPositive (H x)) (g := Inv.inv)
  · apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (realPolarPositive_posDef (h x)).det_pos.ne'
  · exact (continuous_realPolarPositive.comp hc).continuousAt

theorem realPolar_mul_positive {H : M} (h : IsUnit H) :
    realPolar H * realPolarPositive H = H := by
  rw [realPolar, Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
    (realPolarPositive_posDef h).isUnit), Matrix.mul_one]

theorem realPolar_orthogonal {H : M} (h : IsUnit H) : (realPolar H)ᵀ * realPolar H = 1 := by
  let P := realPolarPositive H
  have hp : P.PosDef := realPolarPositive_posDef h
  have ht : Pᵀ = P := hp.isHermitian.eq
  have hd := (isUnit_iff_isUnit_det _).mp hp.isUnit
  have hs : P * P = Hᵀ * H :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self H).nonneg
  change (H * P⁻¹)ᵀ * (H * P⁻¹) = 1
  rw [transpose_mul, transpose_nonsing_inv, ht, Matrix.mul_assoc, ← Matrix.mul_assoc Hᵀ,
    ← hs, Matrix.mul_assoc P, mul_nonsing_inv _ hd, Matrix.mul_one, nonsing_inv_mul _ hd]

theorem realPolar_det_pos {H : M} (h : 0 < H.det) : (realPolar H).det = 1 := by
  have hu : IsUnit H := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h.ne')
  have he := congrArg Matrix.det (realPolar_orthogonal hu)
  rw [det_mul, det_transpose, det_one] at he
  have hd : 0 < (realPolar H).det := by
    rw [realPolar, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_pos h (inv_pos.mpr (realPolarPositive_posDef hu).det_pos)
  nlinarith

theorem realPolar_mul_posDef {U P : M} (hU : Uᵀ * U = 1) (hP : P.PosDef) :
    realPolar (U * P) = U := by
  have he : (U * P)ᵀ * (U * P) = P * P := by
    rw [transpose_mul, show Pᵀ = P from hP.isHermitian.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
      hU, Matrix.one_mul]
  rw [realPolar, realPolarPositive, he, CFC.sqrt_mul_self _ hP.posSemidef.nonneg,
    Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hP.isUnit), Matrix.mul_one]

theorem realPolar_posDef {H : M} (h : H.PosDef) : realPolar H = 1 := by
  simpa using realPolar_mul_posDef (U := 1) (by simp) h

private theorem realPolar_frame {L R P : M} (hL : Lᵀ * L = 1) (hR : Rᵀ * R = 1)
    (hP : P.PosDef) : realPolar (L * P * Rᵀ) = L * Rᵀ := by
  have hU : (L * Rᵀ)ᵀ * (L * Rᵀ) = 1 := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Lᵀ, hL,
      Matrix.one_mul, mul_eq_one_comm.mp hR]
  have hinj : Function.Injective (Rᵀ).mulVec :=
    (show Function.LeftInverse R.mulVec (Rᵀ).mulVec from
      fun x => by rw [mulVec_mulVec, mul_eq_one_comm.mp hR, one_mulVec]).injective
  have hp : (R * P * Rᵀ).PosDef := by
    simpa using hP.conjTranspose_mul_mul_same hinj
  rw [← realPolar_mul_posDef hU hp]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ R, hR, Matrix.one_mul]

theorem RealSingularFrames.polar {H L R : M} {u : Fin k → ℝ}
    (h : RealSingularFrames H u L R) : realPolar H = L * Rᵀ := by
  rw [h.eq, realPolar_frame h.left h.right (posDef_diagonal_iff.mpr h.pos)]

theorem realPolar_orthogonal_mul {L H R : M} (hL : Lᵀ * L = 1) (h : IsUnit H)
    (hR : Rᵀ * R = 1) : realPolar (L * H * Rᵀ) = L * realPolar H * Rᵀ := by
  have hu : (L * realPolar H)ᵀ * (L * realPolar H) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᵀ, hL, Matrix.one_mul,
      realPolar_orthogonal h]
  rw [← realPolar_frame hu hR (realPolarPositive_posDef h),
    Matrix.mul_assoc L (realPolar H), realPolar_mul_positive h]

theorem realPolar_transpose {H : M} (h : IsUnit H) : realPolar Hᵀ = (realPolar H)ᵀ := by
  have he := realPolar_frame (L := 1) (by simp) (realPolar_orthogonal h) (realPolarPositive_posDef h)
  have ht : (realPolarPositive H)ᵀ = realPolarPositive H :=
    (realPolarPositive_posDef h).isHermitian.eq
  conv_lhs => arg 1; arg 1; rw [← realPolar_mul_positive h]
  rw [transpose_mul, ht]
  simpa using he

theorem det_realExtendRow (t : ℝ) (v : Fin k → ℝ) (H : M) :
    (realExtendRow t v H).det = t * H.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  have he : (realExtendRow t v H).submatrix Fin.succ Fin.succ = H := by
    ext i j
    simp
  simp [he]

theorem continuous_realExtendRow (t : ℝ) (H : M) :
    Continuous fun v : Fin k → ℝ => realExtendRow t v H := by
  apply continuous_matrix
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp <;> fun_prop

end Langlands.KazhdanPatterson.KPArchRadial
