import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Leading term of a homogeneous polynomial along affine lines -/

noncomputable section

namespace Langlands.Analysis

open Finset Polynomial

universe u w

variable {F : Type u} [Field F] {ι : Type w}

private def linePolynomial (p : MvPolynomial ι F) (x v : ι → F) : F[X] :=
  MvPolynomial.eval₂Hom C (fun i => C (v i) * X + C (x i)) p

private theorem eval_linePolynomial (p : MvPolynomial ι F) (x v : ι → F) (t : F) :
    (linePolynomial p x v).eval t = MvPolynomial.eval (fun i => x i + t * v i) p := by
  have h : (evalRingHom t).comp (MvPolynomial.eval₂Hom C (fun i => C (v i) * X + C (x i))) =
      MvPolynomial.eval (fun i => x i + t * v i) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C]
      change (C a).eval t = a
      simp
    · intro i
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
      change (C (v i) * X + C (x i)).eval t = x i + t * v i
      simp only [eval_add, eval_mul, eval_C, eval_X]
      ring
  exact DFunLike.congr_fun h p

private theorem coeff_prod_of_natDegree_le' (s : Finset ι) (q : ι → F[X]) (d : ι → ℕ)
    (hq : ∀ i ∈ s, (q i).natDegree ≤ d i) :
    (∏ i ∈ s, q i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (q i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs (j : ι) (hj : j ∈ s) : (q j).natDegree ≤ d j := hq j (mem_insert_of_mem hj)
    have hp : (∏ j ∈ s, q j).natDegree ≤ ∑ j ∈ s, d j :=
      (natDegree_prod_le _ _).trans (sum_le_sum hs)
    rw [prod_insert hi, sum_insert hi, prod_insert hi,
      coeff_mul_add_eq_of_natDegree_le (hq i (mem_insert_self _ _)) hp, ih hs]

private theorem linePolynomial_top (p : MvPolynomial ι F) {d : ℕ} (hp : p.IsHomogeneous d)
    (x v : ι → F) :
    (linePolynomial p x v).natDegree ≤ d ∧
      (linePolynomial p x v).coeff d = MvPolynomial.eval v p := by
  classical
  let l (i : ι) := C (v i) * X + C (x i)
  have hl (i : ι) : (l i).natDegree ≤ 1 := by
    have h := natDegree_mul_le (p := C (v i)) (q := X)
    have h' : (C (v i) * X).natDegree ≤ 1 := by simpa using h
    exact (natDegree_add_le _ _).trans (max_le h' (by simp))
  have hlc (i : ι) : (l i).coeff 1 = v i := by simp [l, coeff_mul_X]
  have hd (e : ι →₀ ℕ) (he : e ∈ p.support) : ∑ i ∈ e.support, e i = d :=
    (hp.degree_eq_sum_deg_support he).symm
  have hlPow (e : ι →₀ ℕ) (i : ι) : ((l i) ^ e i).natDegree ≤ e i := by
    simpa using natDegree_pow_le_of_le (e i) (hl i)
  have hterm (e : ι →₀ ℕ) (he : e ∈ p.support) :
      (∏ i ∈ e.support, (l i) ^ e i).natDegree ≤ d := by
    rw [← hd e he]
    exact (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => hlPow e i)
  have hpol : linePolynomial p x v =
      ∑ e ∈ p.support, C (p.coeff e) * ∏ i ∈ e.support, (l i) ^ e i := by
    exact MvPolynomial.eval₂_eq C l p
  refine ⟨?_, ?_⟩
  · rw [hpol]
    apply natDegree_sum_le_of_forall_le
    intro e he
    exact (natDegree_mul_le.trans (by simpa using hterm e he))
  · rw [hpol, finsetSum_coeff]
    have heval : MvPolynomial.eval v p = ∑ e ∈ p.support, p.coeff e * ∏ i ∈ e.support, v i ^ e i :=
      MvPolynomial.eval_eq v p
    rw [heval]
    apply Finset.sum_congr rfl
    intro e he
    rw [coeff_C_mul]
    congr 1
    rw [← hd e he, coeff_prod_of_natDegree_le' _ _ _ (fun i _ => hlPow e i)]
    apply Finset.prod_congr rfl
    intro i _
    simpa [hlc] using coeff_pow_of_natDegree_le (p := l i) (m := e i) (hl i)

/-- A nonzero homogeneous polynomial admits a direction along which all affine
line restrictions have the same nonzero leading coefficient and degree. -/
def HomogeneousPolynomialLineStatement (F : Type u) [Field F] [Infinite F]
    (ι : Type w) : Prop :=
  ∀ (p : MvPolynomial ι F) (d : ℕ), p.IsHomogeneous d → p ≠ 0 →
    ∃ (v : ι → F) (c : F), c ≠ 0 ∧ ∀ x : ι → F, ∃ q : F[X],
      q.natDegree = d ∧ q.leadingCoeff = c ∧
      ∀ t : F, q.eval t = MvPolynomial.eval (x + t • v) p

theorem homogeneousPolynomialLine [Infinite F] : HomogeneousPolynomialLineStatement F ι := by
  classical
  intro p d hp hne
  have hex : ∃ v : ι → F, MvPolynomial.eval v p ≠ 0 := by
    by_contra! h
    exact hne (MvPolynomial.funext (fun x => by simpa using h x))
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, MvPolynomial.eval v p, hv, fun x => ?_⟩
  let q := linePolynomial p x v
  obtain ⟨hd, hc⟩ := linePolynomial_top p hp x v
  have hq : q.natDegree = d := le_antisymm hd (le_of_not_gt fun h =>
    hv (hc.symm.trans (coeff_eq_zero_of_natDegree_lt h)))
  refine ⟨q, hq, ?_, fun t => ?_⟩
  · rw [leadingCoeff, hq]
    exact hc
  · exact eval_linePolynomial p x v t

end Langlands.Analysis
