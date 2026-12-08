import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Projection

/-! # The determinant of a map preserving a symmetric form and fixing its radical -/

noncomputable section

open Function LinearMap Matrix Module
open LinearMap (BilinForm)

set_option autoImplicit false

namespace Langlands.Analysis

universe u

section

variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A linear map preserving a symmetric form and fixing its kernel pointwise
has determinant of absolute value one. -/
theorem abs_det_eq_one_of_bilinForm_invariance (B : BilinForm ℝ V) (hB : B.IsSymm)
    (A : V →ₗ[ℝ] V) (hA : ∀ x y, B (A x) (A y) = B x y)
    (hfix : ∀ x ∈ B.ker, A x = x) : |A.det| = 1 := by
  classical
  let K := B.ker
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl K
  let e := K.prodEquivOfIsCompl P hP
  let C := B.restrict P
  have hSplit (x : V) : (↑(e.symm x).1 : V) + (↑(e.symm x).2 : V) = x :=
    e.apply_symm_apply x
  have hZero (k : K) (x : V) : B k x = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp k.2) x
  have hProj (x y : V) : B x y = C (e.symm x).2 (e.symm y).2 := by
    calc
      B x y = B ((↑(e.symm x).1 : V) + ↑(e.symm x).2)
          ((↑(e.symm y).1 : V) + ↑(e.symm y).2) := by rw [hSplit x, hSplit y]
      _ = _ := by
        simp only [map_add, LinearMap.add_apply, hZero, zero_add]
        rw [hB.eq (↑(e.symm x).2 : V) (↑(e.symm y).1 : V), hZero, zero_add]
        rfl
  have hC : C.Nondegenerate := by
    have hCs : C.IsSymm := ⟨fun x y => hB.eq x y⟩
    refine hCs.isRefl.nondegenerate_iff_separatingLeft.mpr
      (LinearMap.separatingLeft_iff_ker_eq_bot.mpr ((Submodule.eq_bot_iff C.ker).mpr ?_))
    intro x hx
    have hCx (z : P) : C x z = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) z
    have hxK : (↑x : V) ∈ K := by
      refine LinearMap.mem_ker.mpr (LinearMap.ext fun y => ?_)
      rw [hProj, show e.symm (x : V) = (0, x) from
        Submodule.prodEquivOfIsCompl_symm_apply_right K P hP x]
      exact hCx _
    have hxKP : (↑x : V) ∈ K ⊓ P := ⟨hxK, x.2⟩
    rw [hP.inf_eq_bot] at hxKP
    exact Subtype.ext (by simpa using hxKP)
  let A' : K × P →ₗ[ℝ] K × P := e.symm.toLinearMap.comp (A.comp e.toLinearMap)
  let D := (LinearMap.snd ℝ K P).comp (A'.comp (LinearMap.inr ℝ K P))
  let U := (LinearMap.fst ℝ K P).comp (A'.comp (LinearMap.inr ℝ K P))
  have hA' (x : K) : A' (x, 0) = (x, 0) := by
    change e.symm (A (e (x, 0))) = _
    rw [show e (x, 0) = (x : V) by simp [e], hfix x x.2]
    exact Submodule.prodEquivOfIsCompl_symm_apply_left K P hP x
  have hD : C.comp D D = C := by
    ext x y
    change C (e.symm (A (e (0, x)))).2 (e.symm (A (e (0, y)))).2 = C x y
    rw [← hProj, hA, show e (0, x) = (x : V) by simp [e],
      show e (0, y) = (y : V) by simp [e]]
    rfl
  let bK := Module.finBasis ℝ K
  let bP := Module.finBasis ℝ P
  let b := bK.prod bP
  have hBlock : LinearMap.toMatrix b b A' =
      Matrix.fromBlocks 1 (LinearMap.toMatrix bP bK U) 0 (LinearMap.toMatrix bP bP D) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, b, Basis.prod_apply, hA', U, D, Matrix.one_apply,
        Finsupp.single_apply, eq_comm]
  have hDet : A.det = D.det := by
    calc
      A.det = A'.det := (LinearMap.det_conj A e.symm).symm
      _ = D.det := by
        rw [← LinearMap.det_toMatrix b, hBlock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
          one_mul, LinearMap.det_toMatrix]
  let M := LinearMap.toMatrix bP bP D
  let N := C.toMatrix bP
  have hN : N.det ≠ 0 := (BilinForm.nondegenerate_iff_det_ne_zero bP).1 hC
  have hEq : Mᵀ * N * M = N := by
    rw [← BilinForm.toMatrix_comp bP bP C D D, hD]
  have hDetEq : M.det * N.det * M.det = N.det := by
    simpa only [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hEq
  have hSq : M.det ^ 2 = 1 := by
    apply mul_right_cancel₀ hN
    calc
      M.det ^ 2 * N.det = M.det * N.det * M.det := by rw [pow_two, mul_right_comm]
      _ = 1 * N.det := hDetEq.trans (one_mul _).symm
  rw [hDet, ← LinearMap.det_toMatrix bP]
  change |M.det| = 1
  rcases sq_eq_one_iff.mp hSq with h | h <;> simp [h]

end

/-- Determinant invariance for a symmetric form with a fixed radical. -/
def AbsDetOfBilinFormInvarianceStatement : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : BilinForm ℝ V), B.IsSymm → ∀ A : V →ₗ[ℝ] V,
    (∀ x y, B (A x) (A y) = B x y) → (∀ x ∈ B.ker, A x = x) → |A.det| = 1

theorem absDetOfBilinFormInvariance : AbsDetOfBilinFormInvarianceStatement.{u} := by
  intro V _ _ _ B hB A hA hfix
  exact abs_det_eq_one_of_bilinForm_invariance B hB A hA hfix

end Langlands.Analysis
