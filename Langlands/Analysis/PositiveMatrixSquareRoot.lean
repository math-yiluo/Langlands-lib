import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Local smooth extensions of the positive matrix square root

At a positive definite complex matrix, the CFC square root agrees locally
on the nonnegative cone with a smooth inverse of the squaring map.
-/

open Filter Matrix
open scoped ComplexOrder ContDiff MatrixOrder Matrix.Norms.L2Operator RightActions Topology

namespace Langlands

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

/-- The derivative of squaring at \(S\) sends \(X\) to \(SX+XS\). -/
def matrixSquareDerivative (S : Mat) : Mat →L[ℂ] Mat :=
  S • ContinuousLinearMap.id ℂ Mat + ContinuousLinearMap.id ℂ Mat <• S

@[simp]
theorem matrixSquareDerivative_apply (S X : Mat) :
    matrixSquareDerivative S X = S * X + X * S :=
  rfl

theorem hasFDerivAt_matrixSquare (S : Mat) :
    HasFDerivAt (fun X : Mat => X * X) (matrixSquareDerivative S) S := by
  exact (hasFDerivAt_id (𝕜 := ℂ) S).mul' (hasFDerivAt_id S)

theorem matrixSquareDerivative_injective {S : Mat} (hS : S.PosDef) :
    Function.Injective (matrixSquareDerivative S) := by
  change Function.Injective (matrixSquareDerivative S).toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hx
  change matrixSquareDerivative S X = 0 at hx
  rw [matrixSquareDerivative_apply] at hx
  let e := Unitary.conjStarAlgAut ℂ Mat (star hS.isHermitian.eigenvectorUnitary)
  let s : ι → ℂ := RCLike.ofReal ∘ hS.isHermitian.eigenvalues
  have he : e S = diagonal s := hS.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have h := congrArg e hx
  rw [map_add, map_mul, map_mul, map_zero, he] at h
  apply e.injective
  rw [map_zero]
  ext i j
  have hij := congrArg (fun M : Mat => M i j) h
  rw [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.zero_apply,
    mul_comm (e X i j), ← add_mul] at hij
  have hs : s i + s j ≠ 0 := by
    change (↑(hS.isHermitian.eigenvalues i) : ℂ) + ↑(hS.isHermitian.eigenvalues j) ≠ 0
    rw [← Complex.ofReal_add]
    exact_mod_cast (add_pos (hS.eigenvalues_pos i) (hS.eigenvalues_pos j)).ne'
  exact (mul_eq_zero.mp hij).resolve_left hs

/-- At a positive definite matrix, the square root has a local smooth
extension from the nonnegative cone to all complex matrices. -/
theorem exists_contDiffAt_matrixSqrt_extension {A : Mat} (hA : A.PosDef) :
    ∃ r : Mat → Mat, ContDiffAt ℂ ∞ r A ∧
      r =ᶠ[𝓝[{M : Mat | 0 ≤ M}] A] CFC.sqrt := by
  let S := CFC.sqrt A
  let f : Mat → Mat := fun X => X * X
  have hS : S.PosDef := (hA.isStrictlyPositive.sqrt A).posDef
  let e : Mat ≃L[ℂ] Mat :=
    (LinearEquiv.ofInjectiveEndo (matrixSquareDerivative S).toLinearMap
      (matrixSquareDerivative_injective hS)).toContinuousLinearEquiv
  have hf : ContDiffAt ℂ ∞ f S := by unfold f; fun_prop
  have hf' : HasFDerivAt f (e : Mat →L[ℂ] Mat) S := by
    have he : (e : Mat →L[ℂ] Mat) = matrixSquareDerivative S := by
      ext X
      rfl
    rw [he]
    exact hasFDerivAt_matrixSquare S
  have hfs : f S = A := CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  let r := hf.localInverse hf' (by simp)
  have hr : ContDiffAt ℂ ∞ r (f S) := hf.to_localInverse hf' (by simp)
  refine ⟨r, hfs ▸ hr, ?_⟩
  have hinv : ∀ᶠ X in 𝓝 S, r (f X) = X :=
    (hf.hasStrictFDerivAt' hf' (by simp)).eventually_left_inverse
  have hsqrt : Tendsto (CFC.sqrt : Mat → Mat) (𝓝[{M : Mat | 0 ≤ M}] A) (𝓝 S) :=
    CFC.continuousOn_sqrt A hA.posSemidef.nonneg
  filter_upwards [hsqrt.eventually hinv, eventually_mem_nhdsWithin] with X hX hnonneg
  change r (CFC.sqrt X * CFC.sqrt X) = CFC.sqrt X at hX
  rwa [CFC.sqrt_mul_sqrt_self _ hnonneg] at hX

theorem contDiffWithinAt_matrixSqrt {A : Mat} (hA : A.PosDef) :
    ContDiffWithinAt ℝ ∞ (CFC.sqrt : Mat → Mat) {M : Mat | 0 ≤ M} A := by
  obtain ⟨r, hr, he⟩ := exists_contDiffAt_matrixSqrt_extension hA
  exact (hr.restrict_scalars ℝ).contDiffWithinAt.congr_of_eventuallyEq_of_mem
    he.symm hA.posSemidef.nonneg

end

end Langlands
