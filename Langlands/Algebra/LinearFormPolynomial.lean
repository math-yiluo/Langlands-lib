import Langlands.Algebra.DirectionalPolynomialDerivative
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! # The polynomial of a linear form in basis coordinates -/

open Function Module MvPolynomial

set_option autoImplicit false

namespace Langlands.Algebra

variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]
  [Fintype ι] [DecidableEq ι]

local notation "Poly" => MvPolynomial ι K

/-- Write a linear form as a homogeneous linear polynomial in the coordinates of a basis. -/
noncomputable def linearFormPolynomial (b : Basis ι K E) : (E →ₗ[K] K) →ₗ[K] Poly :=
  (Finsupp.linearCombination K fun i : ι ↦ (X i : Poly)).comp b.dualBasis.repr.toLinearMap

theorem linearFormPolynomial_eq_toMvPolynomial (b : Basis ι K E) (l : E →ₗ[K] K) :
    linearFormPolynomial b l = l.toMvPolynomial b (Basis.singleton Unit K) () := by
  change Finsupp.linearCombination K (fun i : ι ↦ (X i : Poly)) (b.dualBasis.repr l) = _
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ (fun i a ↦ a • (X i : Poly)) fun i ↦ zero_smul K (X i : Poly)]
  simp only [LinearMap.toMvPolynomial, Matrix.toMvPolynomial, ← C_mul_X_eq_monomial,
    Basis.dualBasis_repr, LinearMap.toMatrix_apply, Basis.singleton_repr, smul_eq_C_mul]

theorem eval_linearFormPolynomial (b : Basis ι K E) (l : E →ₗ[K] K) (x : E) :
    eval (b.repr x) (linearFormPolynomial b l) = l x := by
  rw [linearFormPolynomial_eq_toMvPolynomial, LinearMap.toMvPolynomial_eval_eq_apply,
    LinearEquiv.symm_apply_apply, Basis.singleton_repr]

theorem linearFormPolynomial_injective (b : Basis ι K E) :
    Injective (linearFormPolynomial b) := by
  intro l m h
  ext x
  simpa only [eval_linearFormPolynomial] using congrArg (MvPolynomial.eval (b.repr x)) h

theorem isHomogeneous_linearFormPolynomial (b : Basis ι K E) (l : E →ₗ[K] K) :
    (linearFormPolynomial b l).IsHomogeneous 1 := by
  rw [linearFormPolynomial_eq_toMvPolynomial]
  exact LinearMap.toMvPolynomial_isHomogeneous _ _ _ _

theorem totalDegree_linearFormPolynomial (b : Basis ι K E) {l : E →ₗ[K] K} (hl : l ≠ 0) :
    (linearFormPolynomial b l).totalDegree = 1 :=
  (isHomogeneous_linearFormPolynomial b l).totalDegree <|
    fun h ↦ hl (linearFormPolynomial_injective b (h.trans (map_zero _).symm))

theorem irreducible_linearFormPolynomial (b : Basis ι K E) {l : E →ₗ[K] K} (hl : l ≠ 0) :
    Irreducible (linearFormPolynomial b l) := by
  have hp := totalDegree_linearFormPolynomial b hl
  apply irreducible_of_totalDegree_eq_one hp
  intro a ha
  have hp₀ : linearFormPolynomial b l ≠ 0 := by
    intro he
    rw [he, totalDegree_zero] at hp
    omega
  obtain ⟨m, hm⟩ : ∃ m, (linearFormPolynomial b l).coeff m ≠ 0 := by
    by_contra! h
    apply hp₀
    ext m
    simp [h]
  exact isUnit_iff_ne_zero.mpr fun he ↦ hm (by simpa [he] using ha m)

theorem linearFormPolynomial_eq_smul_of_associated (b : Basis ι K E)
    {l m : E →ₗ[K] K} (h : Associated (linearFormPolynomial b l) (linearFormPolynomial b m)) :
    ∃ a : K, m = a • l := by
  obtain ⟨u, hu⟩ := h
  have hd : (u : Poly).totalDegree = 0 :=
    (isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2
  let a := (u : Poly).coeff 0
  have he : (u : Poly) = C a := totalDegree_eq_zero_iff_eq_C.mp hd
  refine ⟨a, linearFormPolynomial_injective b ?_⟩
  rw [map_smul, smul_eq_C_mul, ← hu, he, mul_comm]

theorem linearPolynomialPullback_linearFormPolynomial (b : Basis ι K E)
    (A : E →ₗ[K] E) (l : E →ₗ[K] K) :
    linearPolynomialPullback b A (linearFormPolynomial b l) = linearFormPolynomial b (l.comp A) := by
  rw [linearFormPolynomial_eq_toMvPolynomial, linearFormPolynomial_eq_toMvPolynomial,
    LinearMap.toMvPolynomial_comp b b]
  rfl

theorem linearFormPolynomial_coord (b : Basis ι K E) (j : ι) :
    linearFormPolynomial b (b.coord j) = X j := by
  change Finsupp.linearCombination K (fun i : ι ↦ (X i : Poly)) (b.dualBasis.repr (b.coord j)) = _
  rw [← congrFun (Basis.coe_dualBasis b) j, b.dualBasis.repr_self,
    Finsupp.linearCombination_single, one_smul]

/-- A linear map of the form \(x\mapsto x-\ell(x)u\) fixes each coordinate
polynomial modulo the linear equation \(\ell\). -/
theorem linearFormPolynomial_dvd_linearPolynomialPullback_X_sub
    (b : Basis ι K E) (l : E →ₗ[K] K) (u : E) (j : ι) :
    linearFormPolynomial b l ∣
      linearPolynomialPullback b (LinearMap.id - l.smulRight u) (X j) - X j := by
  rw [← linearFormPolynomial_coord b j, linearPolynomialPullback_linearFormPolynomial, ← map_sub]
  have h : (b.coord j).comp (LinearMap.id - l.smulRight u) - b.coord j = -(b.coord j u) • l := by
    ext x
    simp [LinearMap.smul_apply]
    ring
  rw [h, map_smul, smul_eq_C_mul, mul_comm]
  exact dvd_mul_right _ _

end Langlands.Algebra
