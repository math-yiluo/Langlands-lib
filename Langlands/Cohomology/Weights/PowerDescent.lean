import Langlands.Global.Arithmetic.HarrisProposition48DescentRestrictionCharactersCore
import Langlands.Cohomology.Weights.Polynomial
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Descent of Weil weights along a positive power -/

noncomputable section

open Polynomial

namespace Langlands.Cohomology.Weights

/-- Compose the rational minimal polynomial of `z ^ d` with `X ^ d`.
If `d > 0` and `z ^ d` is algebraic over `ℚ`, its complex zeros are
the `d`-th roots of the rational conjugates of `z ^ d`. -/
def minpolyPowerPullback (z : ℂ) (d : ℕ) : ℚ[X] :=
  (minpoly ℚ (z ^ d)).comp (X ^ d)

@[simp]
theorem aeval_minpolyPowerPullback (z t : ℂ) (d : ℕ) :
    aeval t (minpolyPowerPullback z d) = aeval (t ^ d) (minpoly ℚ (z ^ d)) := by
  simp only [minpolyPowerPullback, aeval_comp, map_pow, aeval_X]

/-- For a positive degree `d`, weight `w` for the `d`-th power over the residue
field of size `q ^ d` descends to weight `w` over the field of size `q`. -/
theorem IsWeilNumber.of_pow {q d : ℕ} {w : ℤ} {z : ℂ} (hd : d ≠ 0)
    (h : IsWeilNumber (q ^ d) w (z ^ d)) : IsWeilNumber q w z := by
  have hz : aeval z (minpolyPowerPullback z d) = 0 := by
    rw [aeval_minpolyPowerPullback, minpoly.aeval]
  have hm : (minpolyPowerPullback z d).Monic := by
    exact (minpoly.monic h.1.isIntegral).comp (monic_X_pow d) (by simpa only [natDegree_X_pow])
  refine ⟨(show IsIntegral ℚ z from ⟨minpolyPowerPullback z d, hm, hz⟩).isAlgebraic, ?_⟩
  intro t ht
  have hroot := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z hz) ht
  rw [aeval_minpolyPowerPullback] at hroot
  have hw := h.2 (t ^ d) hroot
  unfold HasComplexWeight at hw ⊢
  rw [norm_pow, Langlands.Global.Harris.radius_pow] at hw
  exact (pow_left_inj₀ (norm_nonneg t) (Real.rpow_nonneg (Nat.cast_nonneg q) _) hd).mp hw

/-- A Frobenius operator has Weil eigenvalues of weight `w` if its positive
power corresponding to a residue extension has Weil eigenvalues of weight `w`. -/
theorem hasWeilEigenvalues_of_pow {V : Type*} [AddCommGroup V] [Module ℂ V]
    {q d : ℕ} {w : ℤ} (T : Module.End ℂ V) (hd : d ≠ 0)
    (h : ∀ z, (T ^ d).HasEigenvalue z → IsWeilNumber (q ^ d) w z) :
    ∀ z, T.HasEigenvalue z → IsWeilNumber q w z :=
  fun z hz => (h (z ^ d) (hz.pow d)).of_pow hd

end Langlands.Cohomology.Weights
