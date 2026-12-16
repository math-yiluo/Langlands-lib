import Langlands.Algebra.AffineJet.PolynomialLifting

/-! # First-order expansion of polynomial maps over power series -/

namespace Langlands.AffineJet

open MvPolynomial

universe u v w

namespace FirstOrder

variable {k : Type u} {J : Type w}

/-- For an increment `h` divisible by `X ^ M`, the change `p (x + h) - p (x)` of a polynomial
value is divisible by `X ^ M`, and its difference from the linear term
`∑ j, (∂ p / ∂ j) (x) * h j` is divisible by `X ^ (2 * M)`. -/
theorem eval_add_sub_dvd [CommRing k] [Fintype J]
    (x h : J → PowerSeries k) (M : ℕ) (hh : ∀ j, PowerSeries.X ^ M ∣ h j)
    (p : MvPolynomial J (PowerSeries k)) :
    PowerSeries.X ^ M ∣ eval (x + h) p - eval x p ∧
      PowerSeries.X ^ (2 * M) ∣
        eval (x + h) p - eval x p - ∑ j, eval x (pderiv j p) * h j := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, add_sub_add_comm]
    exact ⟨dvd_add hp.1 hq.1, dvd_add hp.2 hq.2⟩
  | mul_X p w hp =>
    obtain ⟨h1, h2⟩ := hp
    set S := ∑ j, eval x (pderiv j p) * h j
    have hsum : ∑ j, eval x (pderiv j (p * X w)) * h j = x w * S + eval x p * h w := by
      simp only [pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, eval_X, S,
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_eq_single w]
        · simp
        · intro j _ hj
          simp [pderiv_X_of_ne (Ne.symm hj)]
        · simp
    constructor
    · rw [map_mul, map_mul, eval_X, eval_X, Pi.add_apply]
      exact dvd_mul_sub_mul h1 (by simpa using hh w)
    · rw [hsum]
      have remainder : eval (x + h) (p * X w) - eval x (p * X w) - (x w * S + eval x p * h w) =
          x w * (eval (x + h) p - eval x p - S) + h w * (eval (x + h) p - eval x p) := by
        simp only [map_mul, eval_X, Pi.add_apply]
        ring
      rw [remainder]
      refine dvd_add (dvd_mul_of_dvd_right h2 _) ?_
      rw [two_mul, pow_add]
      exact mul_dvd_mul (hh w) h1

/-- Polynomial evaluation preserves congruence modulo `X ^ M`. -/
theorem eval_sub_dvd [CommRing k] [Fintype J] {x x' : J → PowerSeries k} {M : ℕ}
    (h : ∀ j, PowerSeries.X ^ M ∣ x' j - x j) (p : MvPolynomial J (PowerSeries k)) :
    PowerSeries.X ^ M ∣ eval x' p - eval x p := by
  have := (eval_add_sub_dvd x (x' - x) M h p).1
  rwa [add_sub_cancel] at this

end FirstOrder

/-- **First-order expansion** (GKM, display (10.3.2)). -/
theorem firstOrder : FirstOrderStatement.{u, v, w} := by
  intro k I J _ _ f x h M hh i
  exact (FirstOrder.eval_add_sub_dvd x h M hh (f i)).2

end Langlands.AffineJet
