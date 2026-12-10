import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! # Directional polynomial differentiation and linear substitution -/

open Function Module MvPolynomial

set_option autoImplicit false

namespace Langlands.Algebra

variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]
  [Fintype ι] [DecidableEq ι]

local notation "Poly" => MvPolynomial ι K

/-- In polynomial coordinates given by a basis, a direction defines a constant-coefficient
derivation as the linear combination of the coordinate derivatives. -/
noncomputable def directionalPolynomialDerivative (b : Basis ι K E) :
    E →ₗ[K] Derivation K Poly Poly :=
  (Finsupp.linearCombination K (fun i : ι ↦ pderiv (R := K) i)).comp b.repr.toLinearMap

omit [DecidableEq ι] in
theorem directionalPolynomialDerivative_apply (b : Basis ι K E) (v : E) (p : Poly) :
    directionalPolynomialDerivative b v p = ∑ i, b.repr v i • pderiv i p := by
  have h : directionalPolynomialDerivative b v = ∑ i, b.repr v i • pderiv i := by
    change Finsupp.linearCombination K (fun i : ι ↦ pderiv (R := K) i) (b.repr v) = _
    rw [Finsupp.linearCombination_apply]
    exact Finsupp.sum_fintype (b.repr v) (fun i a ↦ a • pderiv i)
      (fun i ↦ zero_smul K (pderiv i))
  rw [h]
  change (FunLike.coeAddMonoidHom (Derivation K Poly Poly) Poly Poly
    (∑ i, b.repr v i • pderiv i)) p = _
  rw [map_sum, Finset.sum_apply]
  rfl

@[simp]
theorem directionalPolynomialDerivative_X (b : Basis ι K E) (v : E) (i : ι) :
    directionalPolynomialDerivative b v (X i) = C (b.repr v i) := by
  rw [directionalPolynomialDerivative_apply]
  simp [pderiv_X, Pi.single_apply, Finset.sum_ite_eq, smul_eq_C_mul]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem directionalPolynomialDerivative_C (b : Basis ι K E) (v : E) (a : K) :
    directionalPolynomialDerivative b v (C a) = 0 :=
  (directionalPolynomialDerivative b v).map_algebraMap a

/-- Pull back a polynomial along a linear map in the coordinates of the same basis. -/
noncomputable def linearPolynomialPullback (b : Basis ι K E) (A : E →ₗ[K] E) :
    Poly →ₐ[K] Poly :=
  aeval (A.toMvPolynomial b b)

theorem directionalPolynomialDerivative_linearPolynomialPullback_X
    (b : Basis ι K E) (A : E →ₗ[K] E) (v : E) (i : ι) :
    directionalPolynomialDerivative b v (linearPolynomialPullback b A (X i)) =
      C (b.repr (A v) i) := by
  rw [linearPolynomialPullback, aeval_X, LinearMap.toMvPolynomial, Matrix.toMvPolynomial, map_sum]
  simp only [← C_mul_X_eq_monomial, Derivation.leibniz, directionalPolynomialDerivative_C,
    directionalPolynomialDerivative_X, smul_eq_mul, mul_zero, add_zero, ← C_mul, ← map_sum]
  exact congrArg C (congrFun (LinearMap.toMatrix_mulVec_repr b b A v) i)

/-- The polynomial chain rule for a linear substitution. -/
theorem directionalPolynomialDerivative_linearPolynomialPullback
    (b : Basis ι K E) (A : E →ₗ[K] E) (v : E) (p : Poly) :
    directionalPolynomialDerivative b v (linearPolynomialPullback b A p) =
      linearPolynomialPullback b A (directionalPolynomialDerivative b (A v) p) := by
  let r := linearPolynomialPullback b A
  induction p using MvPolynomial.induction_on with
  | C a =>
    change directionalPolynomialDerivative b v (r (C a)) =
      r (directionalPolynomialDerivative b (A v) (C a))
    simp [r, linearPolynomialPullback]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Derivation.leibniz, hp, directionalPolynomialDerivative_linearPolynomialPullback_X,
      directionalPolynomialDerivative_X, smul_eq_mul, map_add]
    rw [show linearPolynomialPullback b A (C (b.repr (A v) i)) = C (b.repr (A v) i) from
      aeval_C _ _]

omit [DecidableEq ι] in
theorem IsHomogeneous.directionalPolynomialDerivative
    (b : Basis ι K E) (v : E) {p : Poly} {n : ℕ} (hp : p.IsHomogeneous n) :
    (directionalPolynomialDerivative b v p).IsHomogeneous (n - 1) := by
  rw [directionalPolynomialDerivative_apply]
  exact IsHomogeneous.sum _ _ _ fun i _ ↦
    (homogeneousSubmodule ι K (n - 1)).smul_mem _ (hp.pderiv (i := i))

end Langlands.Algebra
