import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Coprimality of a reduced equation and its first variation -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open MvPolynomial

set_option maxHeartbeats 900000

variable {ι k : Type*} [Field k]

/-- The linear coefficient of a polynomial on a first jet, with the
velocity variables in the outer polynomial ring. -/
def firstVariation [Fintype ι] (f : MvPolynomial ι k) :
    MvPolynomial ι (MvPolynomial ι k) := ∑ i, C (pderiv i f) * X i

namespace FirstVariation

private theorem coeff_euler (f : MvPolynomial ι k) (i : ι) (m : ι →₀ ℕ) :
    (X i * pderiv i f).coeff m = (m i : k) * f.coeff m := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  | monomial n a =>
    rw [X_mul_pderiv_monomial, nsmul_eq_mul, ← map_natCast C, coeff_C_mul, coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp

private theorem pderiv_eq_zero_of_dvd {f : MvPolynomial ι k} {i : ι}
    (hd : f ∣ pderiv i f) : pderiv i f = 0 := by
  by_contra hn
  have h : (X i * pderiv i f).totalDegree ≤ f.totalDegree := by
    apply totalDegree_le_of_support_subset
    intro m hm
    rw [mem_support_iff, coeff_euler, mul_ne_zero_iff] at hm
    exact mem_support_iff.mpr hm.2
  rw [totalDegree_mul_of_isDomain (X_ne_zero i) hn, totalDegree_X] at h
  have := totalDegree_le_of_dvd_of_isDomain hd hn
  omega

private theorem pow_of_pderiv_zero (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {f : MvPolynomial ι k} (h : ∀ i, pderiv i f = 0) : ∃ g, f = g ^ p := by
  classical
  have hm (m : ι →₀ ℕ) (hm : m ∈ f.support) :
      ∃ y : MvPolynomial ι k, monomial m (f.coeff m) = y ^ p := by
    have hd (i : ι) : p ∣ m i := by
      apply (CharP.cast_eq_zero_iff k p _).mp
      apply (mul_eq_zero.mp _).resolve_right (mem_support_iff.mp hm)
      rw [← coeff_euler, h, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    let n := m.mapRange (fun e => e / p) (Nat.zero_div p)
    have he : p • n = m := by
      ext i
      rw [Finsupp.smul_apply, smul_eq_mul]
      exact Nat.mul_div_cancel' (hd i)
    obtain ⟨a, ha⟩ := (frobeniusEquiv k p).surjective (f.coeff m)
    refine ⟨monomial n a, ?_⟩
    rw [monomial_pow, he, ← frobeniusEquiv_def, ha]
  choose! y hy using hm
  refine ⟨∑ m ∈ f.support, y m, ?_⟩
  change f = frobenius (MvPolynomial ι k) p _
  rw [map_sum]
  exact f.as_sum.trans (Finset.sum_congr rfl hy)

/-- A squarefree equation over a perfect field of prime characteristic has
no common nonunit divisor with all of its partial derivatives. -/
theorem unit_of_dvd_partials (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {f g : MvPolynomial ι k} (hf : Squarefree f) (hg : g ∣ f)
    (hd : ∀ i, g ∣ pderiv i f) : IsUnit g := by
  obtain ⟨a, rfl⟩ := hg
  have hz : ∀ i, pderiv i g = 0 := by
    intro i
    apply pderiv_eq_zero_of_dvd
    apply (IsRelPrime.of_squarefree_mul hf).dvd_of_dvd_mul_right
    specialize hd i
    rw [pderiv_mul] at hd
    exact (dvd_add_left (dvd_mul_right g _)).mp hd
  obtain ⟨b, rfl⟩ := pow_of_pderiv_zero p hz
  have hp : p.Prime := Fact.out
  by_contra h
  exact (hf.of_mul_left.eq_zero_or_one_of_pow_of_not_isUnit (fun hb => h (hb.pow p))).elim
    hp.ne_zero hp.ne_one

theorem coeff_single [Fintype ι] (f : MvPolynomial ι k) (i : ι) :
    (firstVariation f).coeff (Finsupp.single i 1) = pderiv i f := by
  classical
  simp only [firstVariation, coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem isRelPrime [Fintype ι] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {f : MvPolynomial ι k} (hf : Squarefree f) :
    IsRelPrime (C f) (firstVariation f) := by
  intro g hg hd
  obtain ⟨a, ha, rfl⟩ := (dvd_C_iff_exists hf.ne_zero).mp hg
  apply IsUnit.map C
  apply unit_of_dvd_partials p hf ha
  intro i
  rw [← coeff_single f i]
  exact (C_dvd_iff_dvd_coeff a (firstVariation f)).mp hd _

end FirstVariation
end Langlands.Endoscopy.Weighted
