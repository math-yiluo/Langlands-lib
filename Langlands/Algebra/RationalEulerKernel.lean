import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Tactic.LinearCombination

/-! # The constant kernel of a shifted quadratic Euler operator -/

noncomputable section

set_option autoImplicit false

open Finset MvPolynomial
open scoped MonomialOrder

namespace Langlands

variable {σ F : Type*}

section PolynomialEuler

variable [CommRing F]

/-- The polynomial Euler derivation in the variable `i`. -/
def mvPolynomialEuler (i : σ) : Derivation F (MvPolynomial σ F) (MvPolynomial σ F) :=
  (X i : MvPolynomial σ F) • pderiv i

theorem mvPolynomialEuler_X [DecidableEq σ] (i j : σ) :
    mvPolynomialEuler i (X j : MvPolynomial σ F) = if j = i then X j else 0 := by
  simp only [mvPolynomialEuler, Derivation.smul_apply, smul_eq_mul, pderiv_X]
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

theorem mvPolynomialEuler_coeff (i : σ) (p : MvPolynomial σ F) (d : σ →₀ ℕ) :
    (mvPolynomialEuler i p).coeff d = (d i : F) * p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [mvPolynomialEuler, Derivation.smul_apply, smul_eq_mul,
      X_mul_pderiv_monomial, coeff_smul, nsmul_eq_mul]
    simp only [coeff_monomial]
    split_ifs with h
    · subst e
      rfl
    · rw [mul_zero, mul_zero]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]

end PolynomialEuler

variable [Field F]

private abbrev eulerPower (i : σ) (r : ℕ) : Module.End F (MvPolynomial σ F) :=
  (mvPolynomialEuler i).toLinearMap ^ r

private theorem coeff_eulerPower (i : σ) (r : ℕ) (p : MvPolynomial σ F) (d : σ →₀ ℕ) :
    (eulerPower i r p).coeff d = (d i : F) ^ r * p.coeff d := by
  induction r generalizing p with
  | zero => simp [eulerPower]
  | succ r ih =>
    change ((((mvPolynomialEuler i).toLinearMap ^ (r + 1)) p).coeff d) = _
    rw [pow_succ, Module.End.mul_apply,
      show (mvPolynomialEuler i).toLinearMap p = mvPolynomialEuler i p from rfl, ih,
      mvPolynomialEuler_coeff, pow_succ, mul_assoc]

private theorem degree_eulerPower_le (m : MonomialOrder σ) (i : σ) (r : ℕ)
    (p : MvPolynomial σ F) : m.degree (eulerPower i r p) ≼[m] m.degree p := by
  rw [m.degree_le_iff]
  intro d hd
  apply m.le_degree
  rw [mem_support_iff, coeff_eulerPower] at hd
  exact mem_support_iff.mpr (fun h => hd (by rw [h, mul_zero]))

private def eulerSkew (i : σ) (r : ℕ) (p q : MvPolynomial σ F) : MvPolynomial σ F :=
  q * eulerPower i r p - eulerPower i r q * p

private theorem degree_eulerSkew_le (m : MonomialOrder σ) (i : σ) (r : ℕ)
    (p q : MvPolynomial σ F) : m.degree (eulerSkew i r p q) ≼[m] m.degree q + m.degree p := by
  apply m.degree_sub_le.trans
  apply sup_le
  · exact m.degree_mul_le.trans (by
      simp only [map_add]
      exact add_le_add_right (degree_eulerPower_le m i r p) _)
  · exact m.degree_mul_le.trans (by
      simp only [map_add]
      exact add_le_add_left (degree_eulerPower_le m i r q) _)

private theorem coeff_eulerSkew (m : MonomialOrder σ) (i : σ) (r : ℕ) (p q : MvPolynomial σ F) :
    (eulerSkew i r p q).coeff (m.degree q + m.degree p) =
      m.leadingCoeff q * m.leadingCoeff p *
        ((m.degree p i : F) ^ r - (m.degree q i : F) ^ r) := by
  simp only [eulerSkew, coeff_sub]
  rw [m.coeff_mul_of_add_of_degree_le (le_refl _) (degree_eulerPower_le m i r p),
    m.coeff_mul_of_add_of_degree_le (degree_eulerPower_le m i r q) (le_refl _)]
  simp only [coeff_eulerPower, MonomialOrder.leadingCoeff]
  ring

private def quadraticNumerator (ω : σ → F) (p q : MvPolynomial σ F) (i : σ) :
    MvPolynomial σ F :=
  q * eulerSkew i 2 p q -
    C 2 * (mvPolynomialEuler i q * eulerSkew i 1 p q) +
    C (ω i) * (q * eulerSkew i 1 p q)

private theorem coeff_quadraticNumerator (m : MonomialOrder σ) (ω : σ → F)
    (p q : MvPolynomial σ F) (i : σ) :
    (quadraticNumerator ω p q i).coeff (m.degree q + (m.degree q + m.degree p)) =
      m.leadingCoeff q ^ 2 * m.leadingCoeff p *
        (((m.degree p i : F) - (m.degree q i : F)) ^ 2 +
          ω i * ((m.degree p i : F) - (m.degree q i : F))) := by
  have hq : m.degree (mvPolynomialEuler i q) ≼[m] m.degree q :=
    degree_eulerPower_le m i 1 q
  simp only [quadraticNumerator, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_sub, coeff_C_mul]
  rw [m.coeff_mul_of_add_of_degree_le (le_refl _) (degree_eulerSkew_le m i 2 p q),
    m.coeff_mul_of_add_of_degree_le hq (degree_eulerSkew_le m i 1 p q),
    m.coeff_mul_of_add_of_degree_le (le_refl _) (degree_eulerSkew_le m i 1 p q)]
  simp only [coeff_eulerSkew, mvPolynomialEuler_coeff, MonomialOrder.leadingCoeff, pow_one]
  ring

variable {K : Type*} [Field K] [Algebra F K] [Algebra (MvPolynomial σ F) K]
  [IsScalarTower F (MvPolynomial σ F) K]

theorem derivation_algebraMap_eq_mvPolynomialEuler [DecidableEq σ]
    (D : σ → Derivation F K K)
    (hD : ∀ i j, D i (algebraMap (MvPolynomial σ F) K (X j)) =
      if j = i then algebraMap (MvPolynomial σ F) K (X j) else 0)
    (i : σ) (p : MvPolynomial σ F) :
    D i (algebraMap (MvPolynomial σ F) K p) =
      algebraMap (MvPolynomial σ F) K (mvPolynomialEuler i p) := by
  have h : (D i).compAlgebraMap (MvPolynomial σ F) =
      (Algebra.linearMap (MvPolynomial σ F) K).compDer (mvPolynomialEuler i) := by
    apply MvPolynomial.derivation_ext
    intro j
    change D i (algebraMap _ _ (X j)) = algebraMap _ _ (mvPolynomialEuler i (X j))
    rw [hD, mvPolynomialEuler_X]
    split_ifs <;> simp only [map_zero]
  exact congrArg (fun E : Derivation F (MvPolynomial σ F) K => E p) h

private theorem euler_eulerSkew_one (i : σ) (p q : MvPolynomial σ F) :
    mvPolynomialEuler i (eulerSkew i 1 p q) = eulerSkew i 2 p q := by
  simp only [eulerSkew, eulerPower, pow_one, pow_two, Module.End.mul_apply,
    Derivation.coeFn_coe, map_sub, Derivation.leibniz, smul_eq_mul]
  ring

variable [Fintype σ] [IsFractionRing (MvPolynomial σ F) K]

private theorem sum_quadraticNumerator_eq_zero
    (D : σ → Derivation F K K) (ω : σ → F)
    (hMap : ∀ i p, D i (algebraMap (MvPolynomial σ F) K p) =
      algebraMap (MvPolynomial σ F) K (mvPolynomialEuler i p))
    (p q : MvPolynomial σ F) (z : K)
    (hz : z * algebraMap (MvPolynomial σ F) K q = algebraMap (MvPolynomial σ F) K p)
    (h : ∑ i, (D i (D i z) + algebraMap F K (ω i) * D i z) = 0) :
    ∑ i, quadraticNumerator ω p q i = 0 := by
  let A := algebraMap (MvPolynomial σ F) K
  have hA (i : σ) (p : MvPolynomial σ F) :
      D i (A p) = A (mvPolynomialEuler i p) := hMap i p
  have hfirst (i : σ) :
      D i z * A q ^ 2 = A (eulerSkew i 1 p q) := by
    have hdiff := congrArg (D i) hz
    change D i (z * A q) = D i (A p) at hdiff
    simp only [Derivation.leibniz, smul_eq_mul, hA] at hdiff
    simp only [eulerSkew, eulerPower, pow_one, Derivation.coeFn_coe, map_sub, map_mul]
    linear_combination A q * hdiff - A (mvPolynomialEuler i q) * hz
  have hsecond (i : σ) :
      D i (D i z) * A q ^ 3 =
        A q * A (eulerSkew i 2 p q) - 2 * A (mvPolynomialEuler i q) * A (eulerSkew i 1 p q) := by
    have hdiff := congrArg (D i) (hfirst i)
    change D i (D i z * A q ^ 2) = D i (A (eulerSkew i 1 p q)) at hdiff
    simp only [pow_two, Derivation.leibniz, smul_eq_mul, hA, euler_eulerSkew_one] at hdiff
    linear_combination A q * hdiff - (2 * A (mvPolynomialEuler i q)) * hfirst i
  have hterm (i : σ) : A (quadraticNumerator ω p q i) =
      (D i (D i z) + algebraMap F K (ω i) * D i z) * A q ^ 3 := by
    have hC (c : F) : A (C c) = algebraMap F K c :=
      (IsScalarTower.algebraMap_apply F (MvPolynomial σ F) K c).symm
    simp only [quadraticNumerator, map_add, map_sub, map_mul, hC, map_ofNat]
    linear_combination -hsecond i - (algebraMap F K (ω i) * A q) * hfirst i
  apply IsFractionRing.injective (MvPolynomial σ F) K
  change A (∑ i, quadraticNumerator ω p q i) = A 0
  simp only [map_sum, map_zero, hterm, ← sum_mul, h, zero_mul]

private theorem degree_eq_of_shifted_euler
    (m : MonomialOrder σ) (D : σ → Derivation F K K) (ω : σ → F)
    (hMap : ∀ i p, D i (algebraMap (MvPolynomial σ F) K p) =
      algebraMap (MvPolynomial σ F) K (mvPolynomialEuler i p))
    (hω : ∀ e : σ → ℤ, (∑ i, ((e i : F) ^ 2 + ω i * (e i : F))) = 0 → e = 0)
    (p q : MvPolynomial σ F) (hp : p ≠ 0) (hq : q ≠ 0) (z : K)
    (hz : z * algebraMap (MvPolynomial σ F) K q = algebraMap (MvPolynomial σ F) K p)
    (h : ∑ i, (D i (D i z) + algebraMap F K (ω i) * D i z) = 0) :
    m.degree p = m.degree q := by
  let d := m.degree q + (m.degree q + m.degree p)
  have hcoeff := congrArg (fun p : MvPolynomial σ F => p.coeff d)
    (sum_quadraticNumerator_eq_zero D ω hMap p q z hz h)
  simp only [d, coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    coeff_quadraticNumerator, ← mul_sum] at hcoeff
  have hsum := (mul_eq_zero.mp hcoeff).resolve_left
    (mul_ne_zero (pow_ne_zero _ (m.leadingCoeff_ne_zero_iff.mpr hq))
      (m.leadingCoeff_ne_zero_iff.mpr hp))
  let e (i : σ) : ℤ := (m.degree p i : ℤ) - (m.degree q i : ℤ)
  have he : e = 0 := hω e (by simpa only [e, Int.cast_sub, Int.cast_natCast] using hsum)
  ext i
  exact_mod_cast sub_eq_zero.mp (congrFun he i)

variable [DecidableEq σ]

/-- Nonresonance on the integral exponents implies a constant rational kernel. -/
def RationalEulerKernelStatement
    {σ F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K] [Algebra (MvPolynomial σ F) K]
    [IsScalarTower F (MvPolynomial σ F) K] [Fintype σ] [IsFractionRing (MvPolynomial σ F) K]
    [DecidableEq σ] (_ : MonomialOrder σ) (D : σ → Derivation F K K) (ω : σ → F) : Prop :=
  (∀ i j, D i (algebraMap (MvPolynomial σ F) K (X j)) =
    if j = i then algebraMap (MvPolynomial σ F) K (X j) else 0) →
  (∀ e : σ → ℤ, (∑ i, ((e i : F) ^ 2 + ω i * (e i : F))) = 0 → e = 0) →
  ∀ z : K, (∑ i, (D i (D i z) + algebraMap F K (ω i) * D i z)) = 0 →
    ∃ c : F, z = algebraMap F K c

theorem rationalEulerKernel (m : MonomialOrder σ) (D : σ → Derivation F K K) (ω : σ → F) :
    RationalEulerKernelStatement m D ω := by
  intro hD hω z h
  let A := algebraMap (MvPolynomial σ F) K
  obtain ⟨p, q, hq, hz⟩ := IsFractionRing.div_surjective (MvPolynomial σ F) z
  have hq₀ := nonZeroDivisors.ne_zero hq
  have hqK : A q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  have hz₀ : z * A q = A p := (eq_div_iff hqK).mp hz.symm
  by_cases hp : p = 0
  · exact ⟨0, by simp only [hp, map_zero, zero_div] at hz; simpa using hz.symm⟩
  have hMap := derivation_algebraMap_eq_mvPolynomialEuler D hD
  have hd := degree_eq_of_shifted_euler m D ω hMap hω p q hp hq₀ z hz₀ h
  let c := m.leadingCoeff p / m.leadingCoeff q
  refine ⟨c, ?_⟩
  let p' := p - C c * q
  have hz' : (z - algebraMap F K c) * A q = A p' := by
    have hC : A (C c) = algebraMap F K c :=
      (IsScalarTower.algebraMap_apply F (MvPolynomial σ F) K c).symm
    simp only [p', map_sub, map_mul, sub_mul, hz₀, hC]
  have h' : (∑ i, (D i (D i (z - algebraMap F K c)) +
      algebraMap F K (ω i) * D i (z - algebraMap F K c))) = 0 := by
    simpa only [map_sub, Derivation.map_algebraMap, sub_zero] using h
  by_contra hne
  have hp' : p' ≠ 0 := by
    intro hp'
    rw [hp', map_zero, mul_eq_zero] at hz'
    exact hne (sub_eq_zero.mp (hz'.resolve_right hqK))
  have hd' := degree_eq_of_shifted_euler m D ω hMap hω p' q hp' hq₀ _ hz' h'
  apply (m.coeff_degree_ne_zero_iff.mpr hp')
  rw [hd']
  simp only [p', coeff_sub, coeff_C_mul]
  change p.coeff (m.degree q) - c * m.leadingCoeff q = 0
  rw [show p.coeff (m.degree q) = m.leadingCoeff p by rw [← hd]; rfl]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (m.leadingCoeff_ne_zero_iff.mpr hq₀)).symm

end Langlands
