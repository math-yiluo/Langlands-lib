import Langlands.Analysis.PolynomialExponentialLimitOneDim
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Solutions of monic constant-coefficient equations on real intervals -/

noncomputable section

open Set Polynomial
open scoped ContDiff Polynomial

set_option autoImplicit false

namespace Langlands.Analysis

open PolyExpLimit

private theorem monic_eq_prod_linear (p : ℂ[X]) (hp : p.Monic) :
    ∃ r : ℕ → ℂ, p = ∏ j ∈ Finset.range p.natDegree, (X - C (r j)) := by
  let roots := p.roots.toList
  let r (j : ℕ) := roots[j]?.getD 0
  have hcard : roots.length = p.natDegree := by
    simpa [roots] using (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  refine ⟨r, ?_⟩
  calc
    p = (roots.map fun a => X - C a).prod := by
      rw [Multiset.prod_map_toList, ← (IsAlgClosed.splits p).eq_prod_roots_of_monic hp]
    _ = ∏ j : Fin roots.length, (X - C roots[j.val]) :=
      (Fin.prod_univ_fun_getElem roots fun a => X - C a).symm
    _ = ∏ j : Fin roots.length, (X - C (r j)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [r]
    _ = ∏ j ∈ Finset.range p.natDegree, (X - C (r j)) := by
      rw [Fin.prod_univ_eq_prod_range (fun j => X - C (r j)), hcard]

private def evalDeriv (p : ℂ[X]) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * iteratedDeriv j f t

private theorem evalDeriv_one (f : ℝ → ℂ) (t : ℝ) : evalDeriv 1 f t = f t := by
  simp [evalDeriv]

private theorem evalDeriv_mul_linear (q : ℂ[X]) (hq : q.Monic) (z : ℂ) (f : ℝ → ℂ)
    (t : ℝ) :
    evalDeriv (q * (X - C z)) f t =
      (∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * iteratedDeriv (j + 1) f t) -
        z * evalDeriv q f t := by
  have hd : (q * (X - C z)).natDegree = q.natDegree + 1 := by
    rw [natDegree_mul hq.ne_zero (X_sub_C_ne_zero z), natDegree_X_sub_C]
  have hx :
      (∑ j ∈ Finset.range (q.natDegree + 1 + 1), (q * X).coeff j * iteratedDeriv j f t) =
        ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * iteratedDeriv (j + 1) f t := by
    rw [Finset.sum_range_succ']
    simp only [coeff_mul_X, coeff_mul_X_zero, zero_mul, add_zero]
  have hz :
      (∑ j ∈ Finset.range (q.natDegree + 1 + 1), (q * C z).coeff j * iteratedDeriv j f t) =
        z * evalDeriv q f t := by
    rw [Finset.sum_range_succ, coeff_mul_C, coeff_natDegree_succ_eq_zero, zero_mul, zero_mul,
      add_zero, evalDeriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_mul_C]
    ring
  rw [evalDeriv, hd]
  simp only [mul_sub, coeff_sub, sub_mul, Finset.sum_sub_distrib]
  exact congrArg₂ Sub.sub hx hz

private theorem hasDerivAt_evalDeriv (q : ℂ[X]) (hq : q.Monic) (z : ℂ) {f : ℝ → ℂ} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ f t) :
    HasDerivAt (evalDeriv q f) (z * evalDeriv q f t + evalDeriv (q * (X - C z)) f t) t := by
  have hdiff (j : ℕ) : ContDiffAt ℝ ∞ (iteratedDeriv j f) t := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hf
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact ih.derivWithin (by simp)
  have hderiv (j : ℕ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f t) t := by
    rw [iteratedDeriv_succ]
    exact ((hdiff j).differentiableAt (by simp)).hasDerivAt
  have hsum : HasDerivAt (evalDeriv q f)
      (∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * iteratedDeriv (j + 1) f t) t :=
    HasDerivAt.fun_sum fun j _ => (hderiv j).const_mul (q.coeff j)
  rw [evalDeriv_mul_linear q hq z f t]
  convert hsum using 1
  ring

private theorem eqOn_flow {N : ℕ} (B : Op N) {s : Set ℝ} (hs : IsOpen s)
    (hconn : IsPreconnected s) {Y : ℝ → Fin N → ℂ}
    (hY : ∀ t ∈ s, HasDerivAt Y (B (Y t)) t) :
    ∃ initial : Fin N → ℂ, s.EqOn Y (fun t => NormedSpace.exp ((t : ℂ) • B) initial) := by
  let Z (t : ℝ) := NormedSpace.exp ((t : ℂ) • -B) (Y t)
  have hZ (t : ℝ) (ht : t ∈ s) : HasDerivAt Z 0 t := by
    have hExp : HasDerivAt (fun u : ℝ => NormedSpace.exp ((u : ℂ) • -B))
        (NormedSpace.exp ((t : ℂ) • -B) * -B) t := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using
        (hasDerivAt_exp_smul_const (𝕂 := ℂ) (-B) (t : ℂ)).scomp t
          Complex.ofRealCLM.hasDerivAt
    let restrict := ContinuousLinearMap.restrictScalarsL ℂ (Fin N → ℂ) (Fin N → ℂ) ℝ ℝ
    have hExpReal := restrict.hasFDerivAt.comp_hasDerivAt t hExp
    simpa [Z, restrict, Function.comp_def] using hExpReal.clm_apply (hY t ht)
  obtain ⟨initial, hconst⟩ := hs.exists_is_const_of_deriv_eq_zero hconn
    (fun t ht => (hZ t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hZ t ht).deriv)
  refine ⟨initial, fun t ht => ?_⟩
  rw [← hconst t ht]
  change Y t = NormedSpace.exp ((t : ℂ) • B) (NormedSpace.exp ((t : ℂ) • -B) (Y t))
  rw [← mul_apply_eq_comp, exp_smul_mul_exp_smul_neg]
  rfl

/-- Every smooth solution on an open interval of a monic polynomial equation in
ordinary derivatives is a sum of the monomial exponentials of its ordered roots. -/
def ConstantCoefficientLineODEStatement : Prop :=
  ∀ (p : ℂ[X]), p.Monic → ∃ r : ℕ → ℂ,
    p = ∏ j ∈ Finset.range p.natDegree, (X - C (r j)) ∧
    ∀ (s : Set ℝ), IsOpen s → IsPreconnected s → ∀ (f : ℝ → ℂ),
      (∀ t ∈ s, ContDiffAt ℝ ∞ f t) →
      (∀ t ∈ s, ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * iteratedDeriv j f t = 0) →
      ∃ b : Fin p.natDegree → ℂ, s.EqOn f (fun t => ∑ j, b j * mono r j t)

theorem constantCoefficientLineODE : ConstantCoefficientLineODEStatement := by
  intro p hp
  obtain ⟨r, hr⟩ := monic_eq_prod_linear p hp
  refine ⟨r, hr, fun s hs hconn f hf heq => ?_⟩
  let N := p.natDegree
  have hzero : ∀ t ∈ s, evalDeriv p f t = 0 := heq
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hp0 : p = 1 := by
      rw [hr, show p.natDegree = 0 from hN]
      simp
    refine ⟨0, fun t ht => ?_⟩
    simpa [hp0, hN, show p.natDegree = 0 from hN, evalDeriv_one] using hzero t ht
  let partialProduct (j : ℕ) := ∏ k ∈ Finset.range j, (X - C (r k))
  let Y (t : ℝ) (j : Fin N) := evalDeriv (partialProduct j) f t
  have hmonic (j : ℕ) : (partialProduct j).Monic := by
    exact monic_prod_of_monic _ _ fun k _ => monic_X_sub_C (r k)
  have hY (t : ℝ) (ht : t ∈ s) : HasDerivAt Y (bidiag N r (Y t)) t := by
    apply hasDerivAt_pi.mpr
    intro j
    have hj := hasDerivAt_evalDeriv (partialProduct j) (hmonic j) (r j) (hf t ht)
    rw [bidiag_apply]
    change HasDerivAt (evalDeriv (partialProduct j) f)
      (r j * Y t j + if h : j.val + 1 < N then Y t ⟨j.val + 1, h⟩ else 0) t
    convert hj using 1
    rw [show partialProduct j * (X - C (r j)) = partialProduct (j.val + 1) by
      exact (Finset.prod_range_succ _ _).symm]
    split_ifs with h
    · rfl
    · have hlast : j.val + 1 = N := by have := j.isLt; omega
      rw [hlast, show partialProduct N = p from hr.symm, hzero t ht]
  obtain ⟨initial, hflow⟩ := eqOn_flow (bidiag N r) hs hconn hY
  obtain ⟨b, hb⟩ := sol_eq_sum_mono N r initial
  refine ⟨b, fun t ht => ?_⟩
  have hfirst : Y t ⟨0, hN⟩ = f t := by simp [Y, partialProduct, evalDeriv_one]
  change f t = ∑ j : Fin N, b j * mono r j t
  rw [← hb t, ← hfirst]
  simpa [sol, head, hN] using congrFun (hflow ht) ⟨0, hN⟩

end Langlands.Analysis
