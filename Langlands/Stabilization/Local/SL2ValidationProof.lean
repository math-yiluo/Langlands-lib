import Langlands.Stabilization.Local.SL2Validation
import Langlands.Stabilization.Local.SL2ShellProof
import Langlands.Stabilization.Local.SL2SphericalProof
import Langlands.Stabilization.Local.SL2ChartProof

/-! # Compact inversion and evaluation on the split spherical line -/

noncomputable section
open Real Metric Classical
namespace Langlands.Stabilization.Local.SL2Check
attribute [local instance] torusTD intsMeasurable intsBorel

private theorem spectrum_zero : spectrum 0 = traceValue := by
  funext z
  simp [spectrum]

private theorem inner_mean (R : ℝ) (hr : 0 < R) (hR : R < 1 / 3)
    (n : ℤ) (hn : 0 ≤ n) : circleAverage (spectrum n) 0 R = 0 := by
  lift n to ℕ using hn
  unfold spectrum
  simpa only [zpow_natCast] using
    traceValue_mean_mul R hr hR (fun z => z ^ n) (by fun_prop)

private theorem outer_mean (R : ℝ) (hr : 0 < R) (hR : R < 1 / 3)
    (n : ℤ) (hn : n ≤ 0) : circleAverage (spectrum n) 0 R⁻¹ = 0 := by
  refine Eq.trans ?_ (inner_mean R hr hR (-n) (neg_nonneg.mpr hn))
  rw [circleAverage_eq_circleAverage_zero_one,
    circleAverage_eq_circleAverage_zero_one (R := R), ← circleAverage_zero_one_congr_inv
      (f := fun z => spectrum (-n) (↑R * z + 0))]
  congr 1
  funext z
  simp only [add_zero, Complex.ofReal_inv]
  have hi (w : ℂ) : spectrum n w⁻¹ = spectrum (-n) w := by
    simp [spectrum, inverse_trace, zpow_neg]
  rw [← hi ((R : ℂ) * z⁻¹), mul_inv, inv_inv]

private theorem compact_zero (R : ℝ) (hr : 0 < R) (hR : R < 1 / 3) (n : ℤ) :
    compactCoefficient (spectrum n) (chamber n) R = 0 := by
  rcases lt_trichotomy n 0 with h|h|h
  · simp [compactCoefficient, chamber, h, not_lt.mpr h.le, outer_mean R hr hR n h.le]
  · subst n
    rw [spectrum_zero]
    exact (sphericalStatement.2.2.2.2 R hr hR |>.2.2 _).1
  · simp [compactCoefficient, chamber, h, inner_mean R hr hR n h.le]

private theorem principal_eq : endoscopic = ordinary := by
  let _ : IsEmpty (principalSystem.Proper ()) := inferInstanceAs (IsEmpty Empty)
  unfold endoscopic EndoscopicFamily.principalIntegral EndoscopicFamily.principal
    StableSystem.subtract
  rw [WellFounded.fix_eq]
  simp only [StableSystem.step, Fintype.sum_empty, sub_zero, add_zero]
  rfl

private theorem recursion (u : Regular) : system.Recursion (raw u) (compact u) := by
  intro i f
  rw [Finset.sum_eq_zero, sub_zero]
  · cases i
    · rfl
    · change ℂ at f
      change fromValues weightedAt (delta u) (source.classOf f) = weightedAt u * f
      rw [(chart shell).2.2.2.2.2, mul_comm]
  · intro j hj
    simp only [Finset.mem_filter] at hj
    have h := hj.2
    cases i <;> cases j <;> first | exact absurd h (by decide) | exact map_zero (delta u)

private theorem compact_value (c : ℂ) : compact point true (test c).val = c * (2 / 3) := by
  change fromValues weightedAt (delta point) (source.classOf c) = _
  rw [(chart shell).2.2.2.2.2]
  exact congrArg (c * ·) shell.2.2.2.2.2.2.2.2.2

private theorem ordinary_value (c : ℂ) : ordinary (delta point) (test c).val = c * (7 / 6) := by
  change ordinary (delta point) (source.classOf c) = _
  unfold ordinary
  rw [(chart shell).2.2.2.2.2]
  change c * (weighted - circleAverage (spectrum (degree t)) 0 1) = _
  rw [(chart shell).1, spectrum_zero, sphericalStatement.2.2.2.1, shell.2.2.2.2.2.2.2.2.2]
  ring

private theorem defect_zero : defectMap = 0 := by
  apply LinearMap.ext
  intro x
  have hz : Epsilon.regularDefect torus source {u : T | difference u ≠ 0}
      ordinary endoscopic x.val = 0 := by
    funext i
    simp [Epsilon.regularDefect, principal_eq]
  exact (congrArg (Epsilon.values torus {u : T | difference u ≠ 0}).leftInverse hz).trans
    (map_zero _)

theorem validation : ValidationStatement := by
  refine ⟨compact_zero, recursion, ?_, ?_, defect_zero, ?_⟩
  · intro c
    rw [principal_eq]
    exact ⟨ordinary_value c, ordinary_value c, compact_value c⟩
  · intro R hr hR
    obtain ⟨hz, he⟩ := (sphericalStatement.2.2.2.2 R hr hR).2.2 (1 / 2)
    rw [compact_value, ← he, hz, sub_zero, one_mul]
    exact shell.2.2.2.2.2.2.2.2.2.symm
  · intro u c
    rw [defect_zero, LinearMap.zero_apply, map_zero, principal_eq, sub_self]

end Langlands.Stabilization.Local.SL2Check
