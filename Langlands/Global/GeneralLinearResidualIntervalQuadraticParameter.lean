import Langlands.Global.GeneralLinearResidualSingletonAffineJoin
import Langlands.Global.GeneralLinearResidualSingletonEdgeResolvent

/-! # The quadratic parameter before and after an interval join -/

noncomputable section

open Complex
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {k : ℕ}

/-- Sum of the squares of all block parameters of the intervals with centres `z`. -/
def intervalBlockQuadraticParameter (m : Fin k → ℕ) (z : Fin k → ℂ) : ℂ :=
  ∑ i, ∑ j : Fin (m i), intervalArray (m i) (z i) j ^ 2

theorem intervalBlockQuadraticParameter_eq (m : Fin k → ℕ) (z : Fin k → ℂ) :
    intervalBlockQuadraticParameter m z = (∑ i, (m i : ℂ) * (z i) ^ 2) +
      ((∑ i, ∑ j : Fin (m i), (intervalExponent (m i) j) ^ 2 : ℝ) : ℂ) := by
  have hblock (i : Fin k) :
      (∑ j : Fin (m i), intervalArray (m i) (z i) j ^ 2) =
        (m i : ℂ) * (z i) ^ 2 + ∑ j : Fin (m i), (intervalExponent (m i) j : ℂ) ^ 2 := by
    have hsq (j : Fin (m i)) : intervalArray (m i) (z i) j ^ 2 =
        (z i) ^ 2 + (2 * z i) * (intervalExponent (m i) j : ℂ) +
          (intervalExponent (m i) j : ℂ) ^ 2 := by
      unfold intervalArray
      ring
    have hsum : ∑ j : Fin (m i), (intervalExponent (m i) j : ℂ) = 0 := by
      exact_mod_cast sum_intervalExponent (m i)
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [intervalBlockQuadraticParameter, hblock, Finset.sum_add_distrib, ofReal_sum, ofReal_pow]

theorem intervalLineQuadraticParameter_eq {m d : Fin k → ℕ} (hm : ∀ i, 0 < m i)
    (x : IntervalCentreSpace m d) (u w : IntervalCentreEuclideanSpace m d) (ζ : ℂ) :
    intervalLineQuadraticParameter hm x u w ζ =
      intervalBlockQuadraticParameter m (intervalCentreLine hm x u w ζ) := by
  simp only [intervalLineQuadraticParameter, intervalBlockQuadraticParameter, intervalArray, add_comm]

/-- On the imaginary centre space the quadratic parameter is real and is the
sum of the squared real exponents minus the squared Euclidean norm. -/
theorem intervalBlockQuadraticParameter_imaginaryCentre {m d : Fin k → ℕ}
    (hm : ∀ i, 0 < m i) (w : IntervalCentreEuclideanSpace m d) :
    intervalBlockQuadraticParameter m
      (fun i => ((intervalCentreEuclideanEquiv m d hm).symm w).val i * I) =
      (((∑ i, ∑ j : Fin (m i), (intervalExponent (m i) j) ^ 2) - ‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [intervalBlockQuadraticParameter_eq]
  let e := intervalCentreEuclideanEquiv m d hm
  have hnorm : ‖w‖ ^ 2 = ∑ i, (m i : ℝ) * (e.symm w).val i ^ 2 := by
    have h := norm_sq_intervalCentreEuclideanEquiv m d hm (e.symm w)
    change ‖e (e.symm w)‖ ^ 2 = _ at h
    rwa [e.apply_symm_apply] at h
  rw [ofReal_sub, hnorm, ← neg_add_eq_sub]
  congr 1
  rw [ofReal_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rw [mul_pow, I_sq]
  ring

/-- Joining two interval arrays leaves the quadratic parameter unchanged. -/
theorem intervalBlockQuadraticParameter_join (m : Fin (k + 1) → ℕ) (t : Fin (k + 1))
    (h : Fin k) (z : Fin (k + 1) → ℂ) (z' : Fin k → ℂ)
    (hjoin : Fin.append (intervalArray (m t) (z t))
      (intervalArray (m (t.succAbove h)) (z (t.succAbove h))) =
        intervalArray (m t + m (t.succAbove h)) (z' h))
    (hrest : ∀ i ≠ h, z (t.succAbove i) = z' i) :
    intervalBlockQuadraticParameter m z =
      intervalBlockQuadraticParameter (intervalJoinLengths m t h) z' := by
  let block (n : ℕ) (c : ℂ) := ∑ j : Fin n, intervalArray n c j ^ 2
  let A (i : Fin (k + 1)) := block (m i) (z i)
  let A' (i : Fin k) := block (intervalJoinLengths m t h i) (z' i)
  have hsum (i : Fin k) : A' i = A (t.succAbove i) + if i = h then A t else 0 := by
    by_cases hi : i = h
    · subst i
      have happend := congrArg (fun v => ∑ j, (v j) ^ 2) hjoin
      rw [Fin.sum_univ_add] at happend
      simp only [Fin.append_left, Fin.append_right] at happend
      have hlen : intervalJoinLengths m t h h = m t + m (t.succAbove h) := by
        simp [intervalJoinLengths]
      rw [show A' h = block (m t + m (t.succAbove h)) (z' h) by simp only [A', hlen]]
      simpa only [A, block, ite_eq_left rfl, ite_true, add_comm] using happend.symm
    · have hlen : intervalJoinLengths m t h i = m (t.succAbove i) := by
        simp [intervalJoinLengths, hi]
      simp [A, A', hlen, hi, hrest i hi]
  change (∑ i, A i) = ∑ i, A' i
  rw [Fin.sum_univ_succAbove _ t]
  simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_comm]

/-- At a singleton residue pole the multiplier parameter agrees with that of
the joined intervals in the new imaginary coordinates. -/
theorem intervalLineQuadraticParameter_singletonPole_join
    {m d : Fin (k + 1) → ℕ} (hm : ∀ i, 0 < m i)
    (x : IntervalCentreSpace m d) {t : Fin (k + 1)} (ht : m t = 1)
    (h : Fin k) (hrank : d t = d (t.succAbove h)) {u : IntervalCentreEuclideanSpace m d}
    (hc : 0 < intervalCentreDifference hm t (t.succAbove h) u) (w : IntervalCentreEuclideanSpace m d) :
    let j := t.succAbove h
    let p := singletonLinePole hm x t (intervalCentreDifference hm t j u) j w
    let y := (intervalCentreJoinIsometry hm t h hrank).symm
      (singletonCrossingProjection hm (t.ne_succAbove h) hrank hc w)
    intervalLineQuadraticParameter hm x u w p =
      intervalBlockQuadraticParameter (intervalJoinLengths m t h)
        (singletonPoleJoinCentres hm x ht h hrank hc y) := by
  intro j p y
  rw [intervalLineQuadraticParameter_eq]
  exact intervalBlockQuadraticParameter_join m t h _ _
    (intervalCentreLine_singletonPole_join hm x ht h hrank hc w).1
    (intervalCentreLine_singletonPole_join hm x ht h hrank hc w).2

end Langlands.Global.GeneralLinearResidual
