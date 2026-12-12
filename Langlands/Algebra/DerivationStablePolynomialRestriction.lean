import Batteries.Tactic.OpenPrivate
import Langlands.Algebra.InvariantPolynomialRestriction

/-! # Restriction of a derivation-stable set of polynomials -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.InvariantPolynomialRestriction

open Finsupp MvPolynomial

attribute [local instance] Classical.decEq

variable {k σ : Type*} [Field k] [CharZero k]

open private HasWeightAtLeast weightBound_mul weightBound_pderiv derivation_eq_sum from Langlands.Algebra.InvariantPolynomialRestriction

omit [CharZero k] in
private theorem lowest_component_derivation [Fintype σ]
    {w : σ → ℕ} (hw : ∀ j, w j ≤ 1) {i : σ} (hi : w i = 1) {n : ℕ}
    (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k))
    (a p : MvPolynomial σ k) (ha : a.IsWeightedHomogeneous w 0)
    (h : HasWeightAtLeast w (n + 1) p) (hD : ∀ m, weight w m = n → (D p).coeff m = 0)
    (hcoef : ∀ j, w j = 1 →
      weightedHomogeneousComponent w 0 (D (X j)) = if j = i then a else 0) :
    a * pderiv i (weightedHomogeneousComponent w (n + 1) p) = 0 := by
  classical
  let b (j : σ) := D (X j) - if j = i then a else 0
  have hb (j : σ) : HasWeightAtLeast w (w j) (b j) := by
    intro m hm
    have hm0 : weight w m = 0 := by have := hw j; omega
    have hj : w j = 1 := by have := hw j; omega
    have heq := congrArg (fun q : MvPolynomial σ k => q.coeff m) (hcoef j hj)
    rw [coeff_weightedHomogeneousComponent, hm0, ite_eq_left rfl] at heq
    change (D (X j) - (if j = i then a else 0)).coeff m = 0
    rw [coeff_sub, heq, sub_self]
  have hSum : D p = a * pderiv i p + ∑ j, b j * pderiv j p := by
    rw [derivation_eq_sum]
    simp only [b, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    abel
  have hTerms : HasWeightAtLeast w (n + 1) (∑ j, b j * pderiv j p) := by
    intro m hm
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    apply weightBound_mul (hb j) (weightBound_pderiv j h)
    have := hw j
    omega
  let q := weightedHomogeneousComponent w (n + 1) p
  have hRest : HasWeightAtLeast w (n + 2) (p - q) := by
    intro m hm
    rw [coeff_sub]
    by_cases hEq : weight w m = n + 1
    · simp [q, coeff_weightedHomogeneousComponent, hEq]
    · rw [h m (by omega)]
      simp [q, coeff_weightedHomogeneousComponent, hEq]
  have hRestDeriv : HasWeightAtLeast w (n + 1) (a * pderiv i (p - q)) := by
    have hA : HasWeightAtLeast w 0 a := fun _ hlt => (Nat.not_lt_zero _ hlt).elim
    simpa [hi] using weightBound_mul hA (weightBound_pderiv i hRest)
  have hHomDeriv : (pderiv i q).IsWeightedHomogeneous w n := by
    intro m hm
    rw [coeff_pderiv] at hm
    have hDegree : weight w (m + single i 1) = n + 1 :=
      weightedHomogeneousComponent_isWeightedHomogeneous (n + 1) p
        (left_ne_zero_of_mul hm)
    simpa [map_add, weight_single, hi] using hDegree
  have hHom := ha.mul hHomDeriv
  apply MvPolynomial.ext
  intro m
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hm : weight w m = n
  · have hlt : weight w m < n + 1 := by omega
    have hpDer := hD m hm
    rw [hSum] at hpDer
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hTerms m hlt, add_zero] at hpDer
    have hRestCoeff := hRestDeriv m hlt
    rw [map_sub, mul_sub, coeff_sub, hpDer, zero_sub, neg_eq_zero] at hRestCoeff
    exact hRestCoeff
  · exact not_not.mp (mt (fun h => by simpa using hHom h) hm)

/-- A set of polynomials vanishing on the weight-zero coordinate subspace
consists of zero polynomials if the transverse derivations preserve the set. -/
theorem eq_zero_of_derivation_stable_restriction [Fintype σ] (w : σ → ℕ)
    (hw : ∀ j, w j ≤ 1) (P : MvPolynomial σ k → Prop)
    (hzero : ∀ p, P p → weightedHomogeneousComponent w 0 p = 0)
    (hD : ∀ p, P p → ∀ i, w i = 1 →
      ∃ (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) (a : MvPolynomial σ k),
        a ≠ 0 ∧ a.IsWeightedHomogeneous w 0 ∧ P (D p) ∧
        ∀ j, w j = 1 →
          weightedHomogeneousComponent w 0 (D (X j)) = if j = i then a else 0) :
    ∀ q, P q → q = 0 := by
  classical
  intro q hq
  by_contra hq0
  have hExists : ∃ n, ∃ p, P p ∧ ∃ m, weight w m = n ∧ p.coeff m ≠ 0 := by
    obtain ⟨m, hm⟩ := not_forall.mp (mt MvPolynomial.eq_zero_iff.mpr hq0)
    exact ⟨weight w m, q, hq, m, rfl, hm⟩
  let n := Nat.find hExists
  obtain ⟨p, hp, m, hm, hCoeff⟩ := Nat.find_spec hExists
  have hPos : 0 < n := by
    by_contra! hn
    have hm0 : weight w m = 0 := hm.trans (Nat.eq_zero_of_le_zero hn)
    have heq := congrArg (fun q : MvPolynomial σ k => q.coeff m) (hzero p hp)
    simp only [coeff_weightedHomogeneousComponent, hm0, ite_true,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at heq
    exact hCoeff heq
  have hBound (v : MvPolynomial σ k) (hv : P v) : HasWeightAtLeast w n v := by
    intro s hs
    by_contra h
    have hle := Nat.find_min' hExists ⟨v, hv, s, rfl, h⟩
    exact (not_lt_of_ge hle) hs
  obtain ⟨i, hi, hmi⟩ : ∃ i, w i = 1 ∧ m i ≠ 0 := by
    by_contra! hNone
    have hWeight : weight w m = 0 := by
      rw [weight_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hwj : w j ≠ 1 := fun h => (Finsupp.mem_support_iff.mp hj) (hNone j h)
      have : w j = 0 := by have := hw j; omega
      rw [this, smul_zero]
    rw [hWeight] at hm
    omega
  obtain ⟨D, a, ha, haHom, hStable, hGenerator⟩ := hD p hp i hi
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hPos.ne'
  have hVanishing := lowest_component_derivation hw hi D a p haHom
    (hr ▸ hBound p hp) (fun s hs => hBound (D p) hStable s (by omega)) hGenerator
  have hDerivative := (mul_eq_zero.mp hVanishing).resolve_left ha
  have hValue := congrArg (fun q : MvPolynomial σ k => q.coeff (m - single i 1)) hDerivative
  have hmDegree : weight w m = r + 1 := hm.trans hr
  rw [coeff_pderiv, sub_add_single_one_cancel hmi,
    coeff_weightedHomogeneousComponent, hmDegree, ite_eq_left rfl] at hValue
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hValue
  let exponent : σ →₀ ℕ := m - single i 1
  have hScalar : (exponent i : k) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (exponent i)
  exact hCoeff ((mul_eq_zero.mp hValue).resolve_right hScalar)

end Langlands.Algebra.InvariantPolynomialRestriction
