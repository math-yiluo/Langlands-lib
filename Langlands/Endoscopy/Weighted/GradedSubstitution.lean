import Langlands.CommutativeAlgebra.GradedRegularSubalgebraPolynomialProof
import Langlands.GroupScheme.Rational.TorusLinearization.NoetherianInverse

/-! # Changes of weighted coordinates tangent to the identity -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GradedSubstitution
open MvPolynomial Langlands.CommutativeAlgebra.GradedRegularSubalgebraPolynomial

set_option maxHeartbeats 800000

variable {σ k : Type*} [Field k] {w : σ → ℕ}

/-- Each image has the weight of the variable and agrees with it to first order. -/
def Tangent (w : σ → ℕ) (y : σ → MvPolynomial σ k) : Prop :=
  ∀ i, IsWeightedHomogeneous w (y i) (w i) ∧ homogeneousComponent 1 (y i) = X i

lemma linear_mul_X (p : MvPolynomial σ k) (i : σ) :
    homogeneousComponent 1 (p * X i) = C (constantCoeff p) * X i := by
  rw [homogeneousComponent_mul_of_le (isHomogeneous_X k i) le_rfl, Nat.sub_self,
    homogeneousComponent_zero, constantCoeff_eq]

lemma linear_mul (p q : MvPolynomial σ k) (hq : constantCoeff q = 0) :
    homogeneousComponent 1 (p * q) = C (constantCoeff p) * homogeneousComponent 1 q := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [homogeneousComponent_C_mul, constantCoeff_C]
  | add p r hp hr => rw [add_mul, map_add, hp, hr, map_add, map_add, add_mul]
  | mul_X p i _ =>
    rw [mul_right_comm, linear_mul_X, map_mul, hq, mul_zero, map_zero, zero_mul,
      map_mul, constantCoeff_X, mul_zero, map_zero, zero_mul]

lemma constant_subst (f : MvPolynomial σ k →ₐ[k] MvPolynomial σ k)
    (h : ∀ i, constantCoeff (f (X i)) = 0) (p : MvPolynomial σ k) :
    constantCoeff (f p) = constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [show f (C r) = C r from f.commutes r]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i _ => rw [map_mul, map_mul, h, mul_zero, map_mul, constantCoeff_X, mul_zero]

lemma linear_subst (f : MvPolynomial σ k →ₐ[k] MvPolynomial σ k)
    (h : ∀ i, constantCoeff (f (X i)) = 0) (p : MvPolynomial σ k) :
    homogeneousComponent 1 (f (homogeneousComponent 1 p)) = homogeneousComponent 1 (f p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have he : homogeneousComponent 1 (C r : MvPolynomial σ k) = 0 :=
      homogeneousComponent_eq_zero 1 _ (by simp)
    rw [he, map_zero, map_zero, show f (C r) = C r from f.commutes r, he]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i _ =>
    rw [linear_mul_X, map_mul, show f (C (constantCoeff p)) = C (constantCoeff p)
      from f.commutes _, homogeneousComponent_C_mul, map_mul, linear_mul _ _ (h i),
      constant_subst f h]

lemma linear_weight {p : MvPolynomial σ k} {n : ℕ} (hp : IsWeightedHomogeneous w p n) :
    IsWeightedHomogeneous w (homogeneousComponent 1 p) n := by
  intro d hd
  apply hp
  intro h
  simp [coeff_homogeneousComponent, h] at hd

lemma single_of_weight (hw : ∀ i, 0 < w i) {d : σ →₀ ℕ} {i : σ} (hi : d i ≠ 0)
    (hle : Finsupp.weight w d ≤ w i) : d = Finsupp.single i 1 := by
  have h : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  obtain ⟨e, he⟩ := exists_add_of_le h
  rw [he, map_add, Finsupp.weight_single, one_smul] at hle
  have he' : e = 0 := by
    ext j
    by_contra hj
    have := Finsupp.le_weight_of_ne_zero' w (show e j ≠ 0 from hj)
    have := hw j
    omega
  rwa [he', add_zero] at he

/-- The nonlinear part of a weighted homogeneous polynomial uses lower weights only. -/
lemma nonlinear_mem (hw : ∀ i, 0 < w i) (A : Subalgebra k (MvPolynomial σ k))
    {n : ℕ} (ha : ∀ i, w i < n → X i ∈ A) {p : MvPolynomial σ k}
    (hp : IsWeightedHomogeneous w p n) : p - homogeneousComponent 1 p ∈ A := by
  classical
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, add_sub_add_comm]; exact A.add_mem hp hq
  | monomial d r hd =>
    by_cases h : ∀ i, d i ≠ 0 → w i < n
    · have hm : monomial d r ∈ A := by
        rw [monomial_eq, Finsupp.prod]
        refine A.mul_mem (A.algebraMap_mem r) (A.prod_mem fun i hi => ?_)
        exact A.pow_mem (ha i (h i (Finsupp.mem_support_iff.mp hi))) _
      rw [homogeneousComponent_of_mem (isHomogeneous_monomial r (d := d) rfl)]
      split
      · simp
      · rwa [sub_zero]
    · push Not at h
      obtain ⟨i, hi, hle⟩ := h
      rw [single_of_weight hw hi (hd.trans_le hle), ← C_mul_X_eq_monomial,
        homogeneousComponent_eq_self (isHomogeneous_C_mul_X r i), sub_self]
      exact A.zero_mem

theorem Tangent.surjective {y : σ → MvPolynomial σ k} (h : Tangent w y) (hw : ∀ i, 0 < w i) :
    Function.Surjective (aeval (R := k) y) := by
  let A := (aeval (R := k) y).range
  have hx (n : ℕ) (i : σ) (hi : w i = n) : X i ∈ A := by
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      have hy : y i ∈ A := ⟨X i, aeval_X y i⟩
      have hd := nonlinear_mem hw A (fun j hj => ih (w j) (hj.trans_eq hi) j rfl) (h i).1
      rw [(h i).2] at hd
      simpa using A.sub_mem hy hd
  intro p
  change p ∈ A
  induction p using MvPolynomial.induction_on with
  | C r => exact A.algebraMap_mem r
  | add p q hp hq => exact A.add_mem hp hq
  | mul_X p i hp => exact A.mul_mem hp (hx _ i rfl)

theorem Tangent.bijective [Finite σ] {y : σ → MvPolynomial σ k} (h : Tangent w y)
    (hw : ∀ i, 0 < w i) : Function.Bijective (aeval (R := k) y) :=
  ⟨GroupScheme.TorusLinearization.injective_of_surjective_of_isNoetherianRing
    (aeval (R := k) y).toRingHom (h.surjective hw), h.surjective hw⟩

end Langlands.Endoscopy.Weighted.GradedSubstitution
