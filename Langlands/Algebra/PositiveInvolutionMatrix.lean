import Langlands.Algebra.PositiveInvolution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # The real regular representation of an algebra with a positive involution -/

noncomputable section

namespace Langlands.Shimura.AlgebraInvolution

open scoped InnerProductSpace
open Matrix

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]

private def tracePairing (σ : AlgebraInvolution ℝ A) (x y : A) : ℝ :=
  (LinearMap.trace ℝ A (Algebra.lmul ℝ A (σ x * y)) +
    LinearMap.trace ℝ A (Algebra.lmul ℝ A (σ y * x))) / 2

omit [FiniteDimensional ℝ A] in
private theorem tracePairing_self (σ : AlgebraInvolution ℝ A) (x : A) :
    tracePairing σ x x = LinearMap.trace ℝ A (LinearMap.mulLeft ℝ (σ x * x)) := by
  unfold tracePairing
  change (_ + _) / 2 = LinearMap.trace ℝ A (Algebra.lmul ℝ A (σ x * x))
  ring

@[instance_reducible]
private def traceCore {σ : AlgebraInvolution ℝ A} (hσ : σ.IsPositive) :
    InnerProductSpace.Core ℝ A where
  inner := tracePairing σ
  conj_inner_symm x y := by simp [tracePairing, add_comm]
  re_inner_nonneg x := by
    change 0 ≤ tracePairing σ x x
    rw [tracePairing_self]
    by_cases hx : x = 0
    · simp [hx, show σ 0 = 0 from σ.linear.map_zero]
    · exact (hσ x hx).le
  add_left x y z := by
    simp only [tracePairing, σ.apply_add, add_mul, mul_add, map_add]
    ring
  smul_left x y r := by
    change tracePairing σ (r • x) y = r * tracePairing σ x y
    simp only [tracePairing, σ.apply_smul, smul_mul_assoc, mul_smul_comm, map_smul,
      smul_eq_mul]
    ring
  definite x hx := by
    by_contra hn
    exact (hσ x hn).ne' ((tracePairing_self σ x).symm.trans hx)

/-- The basis of the regular representation, orthonormal for the symmetrized trace pairing. -/
private def traceBasis {σ : AlgebraInvolution ℝ A} (hσ : σ.IsPositive) :
    Module.Basis (Fin (Module.finrank ℝ A)) ℝ A :=
  letI : InnerProductSpace.Core ℝ A := traceCore hσ
  letI := (inferInstance : InnerProductSpace.Core ℝ A).toNormedAddCommGroup
  letI := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ A)
  (stdOrthonormalBasis ℝ A).toBasis

/-- Left multiplication in an orthonormal basis for the symmetrized involution trace pairing. -/
def regularMatrix {σ : AlgebraInvolution ℝ A} (hσ : σ.IsPositive) :
    A →ₐ[ℝ] Matrix (Fin (Module.finrank ℝ A)) (Fin (Module.finrank ℝ A)) ℝ :=
  Algebra.leftMulMatrix (traceBasis hσ)

/-- Left multiplication on a unital algebra is faithful. -/
theorem regularMatrix_injective {σ : AlgebraInvolution ℝ A} (hσ : σ.IsPositive) :
    Function.Injective (regularMatrix hσ) :=
  Algebra.leftMulMatrix_injective _

/-- The positive involution becomes the matrix adjoint in the regular representation. -/
theorem regularMatrix_apply_involution {σ : AlgebraInvolution ℝ A} (hσ : σ.IsPositive) (x : A) :
    regularMatrix hσ (σ x) = star (regularMatrix hσ x) := by
  let : InnerProductSpace.Core ℝ A := traceCore hσ
  let := (inferInstance : InnerProductSpace.Core ℝ A).toNormedAddCommGroup
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ A)
  let b := stdOrthonormalBasis ℝ A
  ext i j
  change Algebra.leftMulMatrix b.toBasis (σ x) i j =
    (Algebra.leftMulMatrix b.toBasis x)ᴴ i j
  simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Matrix.conjTranspose_apply,
    star_trivial, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.coe_toBasis]
  change tracePairing σ (b i) (σ x * b j) = tracePairing σ (b j) (x * b i)
  simp only [tracePairing, σ.apply_mul, σ.apply_apply, mul_assoc]
  ring

end Langlands.Shimura.AlgebraInvolution
