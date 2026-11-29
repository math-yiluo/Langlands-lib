import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Averaging complete fibers in a compact group integral -/

noncomputable section

namespace Langlands.Analysis

open Function MeasureTheory MeasureTheory.Measure Metric Set

universe u v

section TranslatedBalls

variable {V : Type v} [NormedAddCommGroup V] [IsUltrametricDist V]
  [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddLeftInvariant]

/-- A function supported in a closed ultrametric ball with total integral
zero has zero integral on every translate of that ball, in additive coordinates. -/
theorem setIntegral_translate_eq_zero_of_support_ball (φ : V → ℂ) (r : ℝ) (z : V)
    (hφ : support φ ⊆ closedBall 0 r) (hZero : (∫ x, φ x ∂μ) = 0) :
    (∫ x in closedBall 0 r, φ (z + x) ∂μ) = 0 := by
  have hBound (a b : V) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  by_cases hz : ‖z‖ ≤ r
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_add_left_eq_self, hZero]
    intro x hx
    by_contra! hn
    have h := mem_closedBall_zero_iff.mp (hφ hn)
    apply hx
    rw [mem_closedBall_zero_iff, ← neg_add_cancel_left z x]
    exact hBound (-z) (z + x) (by rwa [norm_neg]) h
  · apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := μ) (isClosed_closedBall (x := (0 : V)) (ε := r)).measurableSet]
      with x hx
    by_contra! hn
    have h := mem_closedBall_zero_iff.mp (hφ hn)
    apply hz
    rw [← add_neg_cancel_right z x]
    exact hBound (z + x) (-x) h (by simpa only [norm_neg] using mem_closedBall_zero_iff.mp hx)

end TranslatedBalls

variable {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {V : Type v} [NormedAddCommGroup V] [MeasurableSpace V]
  (ν : Measure G) (μ : Measure V)

/-- Average a continuous kernel on the product of a compact group and a
positive-radius ball. If its fibers over the ball are right translates of
one group function and its fibers over the group all integrate to zero,
then the group integral of that function vanishes. -/
def CompactFiberCancellationProperty : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (f : G → ℂ) (K : G × V → ℂ), Continuous K →
    (∀ t ∈ closedBall (0 : V) r, ∃ u : G, ∀ k : G, K (k, t) = f (k * u)) →
    (∀ k : G, (∫ t in closedBall (0 : V) r, K (k, t) ∂μ) = 0) →
    (∫ k, f k ∂ν) = 0

/-- Let `G` be a compact Hausdorff second-countable topological group with its Borel
σ-algebra and a finite right-invariant measure `ν`, and let `V` be a proper
second-countable normed additive group with its Borel σ-algebra and an additive Haar
measure `μ`. Average a continuous kernel on the product of `G` and a positive-radius
ball of `V`. If its fibers over the ball are right translates of one group function and
its fibers over the group all integrate to zero, then the group integral of that
function vanishes. -/
def CompactFiberCancellationStatement [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    [SecondCountableTopology G] [BorelSpace G] [ProperSpace V] [SecondCountableTopology V]
    [BorelSpace V] [IsFiniteMeasure ν] [ν.IsMulRightInvariant] [μ.IsAddHaarMeasure] : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (f : G → ℂ) (K : G × V → ℂ), Continuous K →
    (∀ t ∈ closedBall (0 : V) r, ∃ u : G, ∀ k : G, K (k, t) = f (k * u)) →
    (∀ k : G, (∫ t in closedBall (0 : V) r, K (k, t) ∂μ) = 0) →
    (∫ k, f k ∂ν) = 0

theorem compactFiberCancellation [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    [SecondCountableTopology G] [BorelSpace G] [ProperSpace V] [SecondCountableTopology V]
    [BorelSpace V] [IsFiniteMeasure ν] [ν.IsMulRightInvariant] [μ.IsAddHaarMeasure] :
    CompactFiberCancellationStatement ν μ := by
  intro r hr f K hK hRight hZero
  let B := closedBall (0 : V) r
  have hB : IsCompact B := isCompact_closedBall _ _
  have hBm := hB.isClosed.measurableSet
  let σ := μ.restrict B
  have : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  have hi : Integrable K (ν.prod σ) := by
    have h := hK.continuousOn.integrableOn_compact (isCompact_univ.prod hB) (μ := ν.prod μ)
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
    exact h
  have hL : (∫ k, ∫ t, K (k, t) ∂σ ∂ν) = 0 := by simp only [σ, B, hZero, integral_zero]
  have hR : (∫ t, ∫ k, K (k, t) ∂ν ∂σ) = ∫ _, (∫ k, f k ∂ν) ∂σ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := μ) hBm] with t ht
    obtain ⟨u, hu⟩ := hRight t ht
    simp_rw [hu]
    exact integral_mul_right_eq_self f u
  have hEq := (integral_prod K hi).symm.trans (integral_prod_symm K hi)
  rw [hL, hR, integral_const] at hEq
  have hMass : σ.real univ ≠ 0 := by
    rw [Measure.real, Measure.restrict_apply_univ]
    have hPos := measure_pos_of_mem_nhds μ (closedBall_mem_nhds (0 : V) hr)
    exact (ENNReal.toReal_pos hPos.ne' hB.measure_lt_top.ne).ne'
  exact (smul_eq_zero.mp hEq.symm).resolve_left hMass

end Langlands.Analysis
