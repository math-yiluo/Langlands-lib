import Langlands.Analysis.ExponentialLaplacePoles
import Mathlib.Analysis.Complex.JensenFormula

/-! # Counting exponential rates by one analytic denominator -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

open Metric MeromorphicOn Set
open scoped Classical
namespace Langlands.Analysis

/-- The half-line transform has no poles outside the closed disk. Inside,
multiplication by `D` gives a germ with at most a removable singularity. -/
def ClearsLaplacePoles (D : ℂ → ℂ) (c : ℂ) (r : ℝ) (u : ℝ → ℂ) : Prop :=
  ∃ L : ℂ → ℂ, IsHalfLineLaplaceContinuation u L ∧
    (∀ z ∉ closedBall c r, 0 ≤ meromorphicOrderAt L z) ∧
    ∀ z ∈ closedBall c r, 0 ≤ meromorphicOrderAt (D * L) z

/-- A single normalized analytic denominator with logarithmic growth bound `B`
for the positive half-line transforms of an arbitrary family of functions. -/
def HasLaplaceDenominator (U : Set (ℝ → ℂ)) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∃ (D : ℂ → ℂ) (c : ℂ) (r : ℝ), 0 < r ∧ D c = 1 ∧
    AnalyticOnNhd ℂ D (closedBall c (2 * r)) ∧
    (∀ z ∈ sphere c (2 * r), ‖D z‖ ≤ Real.exp B) ∧
    ∀ u ∈ U, ClearsLaplacePoles D c r u

/-- Every nonzero coefficient polynomial consumes at least degree plus one
zeros of the denominator at its rate, counted with multiplicity. -/
theorem ClearsLaplacePoles.degree_lt {D : ℂ → ℂ} {c : ℂ} {r : ℝ} {u : ℝ → ℂ}
    (h : ClearsLaplacePoles D c r u) (hr : 0 < r) (hc : D c ≠ 0)
    (hD : AnalyticOnNhd ℂ D (closedBall c r)) {s : Finset ℂ} {p : ℂ → Polynomial ℂ}
    (he : ∀ t : ℝ, u t = expPolynomial s id p t) {z : ℂ} (hz : z ∈ s) (hp : p z ≠ 0) :
    ((p z).natDegree : ℤ) < divisor D (closedBall c r) z := by
  obtain ⟨L, hL, hout, hin⟩ := h
  have ho := hL.order_of_expPolynomial he hz hp
  have hz' : z ∈ closedBall c r := by
    by_contra hnot
    have hneg : meromorphicOrderAt L z < 0 := by
      rw [ho]
      exact WithTop.coe_lt_coe.mpr (neg_neg_of_pos (by positivity))
    exact hneg.not_ge (hout z hnot)
  have hcm := mem_closedBall_self (x := c) hr.le
  have hfin : meromorphicOrderAt D z ≠ ⊤ := by
    apply hD.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_closedBall _ _).isPreconnected hcm hz'
    rw [(hD c hcm).meromorphicOrderAt_eq, (hD c hcm).analyticOrderAt_eq_zero.mpr hc]
    simp
  have hprod := hin z hz'
  rw [meromorphicOrderAt_mul (hD z hz').meromorphicAt (hL.1 z), ho,
    ← WithTop.untop₀_nonneg, WithTop.untop₀_add hfin WithTop.coe_ne_top, WithTop.untop₀_coe] at hprod
  rw [divisor_apply hD.meromorphicOn hz']
  omega

private theorem divisor_count {D : ℂ → ℂ} {c : ℂ} {r B : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hc : D c = 1) (hD : AnalyticOnNhd ℂ D (closedBall c (2 * r)))
    (hb : ∀ z ∈ sphere c (2 * r), ‖D z‖ ≤ Real.exp B) :
    ((∑ᶠ z, divisor D (closedBall c r) z : ℤ) : ℝ) ≤ B / Real.log 2 := by
  have h2 : 0 < 2 * r := by positivity
  have h := AnalyticOnNhd.sum_divisor_le (f := D) (c := c) (r := r) (R := 2 * r)
    (by rwa [abs_of_pos hr]) (by rw [abs_of_pos hr, abs_of_pos h2]; linarith)
    (Real.one_le_exp_iff.mpr hB) (by rwa [abs_of_pos h2]) (by simp [hc]) (by rwa [abs_of_pos h2])
  rwa [abs_of_pos hr, hc, norm_one, div_one, Real.log_exp, mul_div_cancel_right₀ _ hr.ne'] at h

/-- The finite set of possible rates and degree bounds work simultaneously for
all exponential polynomial presentations in the family, including presentations
with some zero polynomials. -/
theorem HasLaplaceDenominator.count {U : Set (ℝ → ℂ)} {B : ℝ} (h : HasLaplaceDenominator U B) :
    ∃ (S : Finset ℂ) (d : ℂ → ℕ), ((∑ z ∈ S, (d z + 1) : ℕ) : ℝ) ≤ B / Real.log 2 ∧
      ∀ u ∈ U, ∀ (s : Finset ℂ) (p : ℂ → Polynomial ℂ),
        (∀ t : ℝ, u t = expPolynomial s id p t) →
        ∀ z ∈ s, p z ≠ 0 → z ∈ S ∧ (p z).natDegree ≤ d z := by
  obtain ⟨hB, D, c, r, hr, hc, hD, hb, hu⟩ := h
  have ha := hD.mono (closedBall_subset_closedBall (show r ≤ 2 * r by linarith))
  let v := divisor D (closedBall c r)
  have hfin := v.finiteSupport (isCompact_closedBall c r)
  let S := hfin.toFinset
  let d (z : ℂ) := (v z).toNat - 1
  have hmem (z : ℂ) : z ∈ S ↔ v z ≠ 0 := hfin.mem_toFinset
  refine ⟨S, d, ?_, ?_⟩
  · apply le_trans _ (divisor_count hr hB hc hD hb)
    have he : ((∑ z ∈ S, (d z + 1) : ℕ) : ℤ) = ∑ᶠ z, v z := by
      rw [finsum_eq_sum_of_support_subset _ (s := S) (fun z hz => (hmem z).mpr hz),
        Nat.cast_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hpos : 0 < v z := lt_of_le_of_ne (show 0 ≤ v z from ha.divisor_nonneg z)
        ((hmem z).mp hz).symm
      unfold d
      omega
    exact_mod_cast le_of_eq he
  intro u hU s p he z hz hp
  have ht : ((p z).natDegree : ℤ) < v z := (hu u hU).degree_lt hr (by simp [hc]) ha he hz hp
  refine ⟨(hmem z).mpr (by omega), ?_⟩
  unfold d
  omega

end Langlands.Analysis
