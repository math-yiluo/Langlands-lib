import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Langlands.Analysis.TraceClassFactorizationProof
import Langlands.Analysis.TraceClassIdealProof
import Langlands.Analysis.HilbertSchmidtBasisProof
import Langlands.Analysis.HilbertSchmidtIdealProof
import Langlands.Analysis.HilbertSchmidtProductTraceProof
import Langlands.Analysis.OperatorTraceProof
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Averaging a translated trace-class operator -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.BaseChange.Unitary

open MeasureTheory Analysis.OperatorIdeals
open scoped CompactlySupported

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (T : H →L[ℂ] H)

/-- A common summable expansion of the trace after arbitrary bounded postcomposition. -/
structure TraceExpansion where
  ι : Type
  countable : Countable ι
  a : ι → H
  b : ι → H
  bound : Summable (fun i => ‖b i‖ * ‖a i‖)
  trace : ∀ L : H →L[ℂ] H, HasSum (fun i => inner ℂ (b i) (L (a i))) (operatorTrace (L.comp T))

theorem exists_traceExpansion (hT : IsTraceClass T) : Nonempty (TraceExpansion T) := by
  obtain ⟨B, C, hB, hC, rfl⟩ := traceClassFactorization H T hT
  obtain ⟨w, d, _⟩ := exists_hilbertBasis ℂ H
  have hs (A : H →L[ℂ] H) (hA : IsHilbertSchmidt A) : Summable (fun i => ‖A (d i)‖ ^ 2) := by
    obtain ⟨w', d', h'⟩ := hA
    exact (hilbertSchmidtBasisIndependence H H w' w A d' d).1.mp h'
  have hsB := hs B hB
  have hsC := hs C.adjoint (isHilbertSchmidt_adjoint C hC)
  let s := Function.support (fun i : w => ‖B (d i)‖ ^ 2)
  have h₀ (i : w) (hi : i ∉ s) : B (d i) = 0 := by
    simpa [s, Function.mem_support] using hi
  refine ⟨⟨s, hsB.countable_support, (fun i => B (d i)), (fun i => C.adjoint (d i)), ?_, ?_⟩⟩
  · apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun i => ?_) ((hsC.add hsB).subtype s)
    dsimp
    nlinarith [sq_nonneg (‖C.adjoint (d i.val)‖ - ‖B (d i.val)‖)]
  · intro L
    have hprod := hilbertSchmidtProductTrace H H w w (L.comp B) C d d
      (isHilbertSchmidt_postcomp B L hB) hC
    have he : traceIn d (C.comp (L.comp B)) = operatorTrace (L.comp (B.comp C)) :=
      hprod.2.2.trans (operatorTraceBasis H _ w d (isTraceClass_postcomp _ L hT)).2.symm
    have hall : HasSum (fun i : w => inner ℂ (C.adjoint (d i)) (L (B (d i))))
        (operatorTrace (L.comp (B.comp C))) := by
      rw [← he]
      simpa only [C.adjoint_inner_left, ContinuousLinearMap.comp_apply, traceIn] using
        hprod.1.of_norm.hasSum
    refine (hasSum_subtype_iff_of_support_subset ?_).2 hall
    intro i hi
    by_contra h
    exact hi (by simp [h₀ i h])

variable {X : Type} [TopologicalSpace X] (π : X → H →L[ℂ] H)
  (hn : ∀ x v, ‖π x v‖ = ‖v‖) (hc : ∀ v, Continuous (fun x => π x v))

include hn hc in
/-- Strong continuity of isometries suffices for continuity of the translated trace. -/
theorem continuous_translatedTrace (hT : IsTraceClass T) :
    Continuous (fun x => operatorTrace ((π x).comp T)) := by
  obtain ⟨e⟩ := exists_traceExpansion T hT
  simp_rw [← fun x => (e.trace (π x)).tsum_eq]
  exact continuous_tsum (fun i => continuous_const.inner (hc (e.a i))) e.bound fun i x =>
    (norm_inner_le_norm _ _).trans (by rw [hn])

include hn hc in
/-- A compactly supported scalar average commutes with the trace of the translated operator. -/
theorem integral_translatedTrace [MeasurableSpace X] [BorelSpace X] [T2Space X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (f : X →C_c ℂ)
    (L : H →L[ℂ] H) (hL : ∀ v, L v = ∫ x, f x • π x v ∂μ) (hT : IsTraceClass T) :
    (∫ x, f x * operatorTrace ((π x).comp T) ∂μ) = operatorTrace (L.comp T) := by
  obtain ⟨e⟩ := exists_traceExpansion T hT
  let := e.countable
  let F := fun i x => f x * inner ℂ (e.b i) (π x (e.a i))
  have hF (i) : Integrable (F i) μ :=
    (f.continuous.mul (continuous_const.inner (hc (e.a i)))).integrable_of_hasCompactSupport
      (f.hasCompactSupport.mul_right)
  have hf : Integrable f μ := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hs : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun i => ?_) (e.bound.mul_left (∫ x, ‖f x‖ ∂μ))
    rw [← integral_mul_const]
    refine integral_mono (hF i).norm (hf.norm.mul_const _) (fun x => ?_)
    dsimp [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (by rw [hn])) (norm_nonneg _)
  have he (i) : (∫ x, F i x ∂μ) = inner ℂ (e.b i) (L (e.a i)) := by
    have hi : Integrable (fun x => f x • π x (e.a i)) μ :=
      (f.continuous.smul (hc _)).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
    change _ = (innerSL ℂ (e.b i)) (L (e.a i))
    rw [hL, ← (innerSL ℂ (e.b i)).integral_comp_comm hi]
    simp only [F, map_smul, smul_eq_mul, innerSL_apply_apply]
  simp_rw [← fun x => (e.trace (π x)).tsum_eq, ← tsum_mul_left]
  rw [← integral_tsum_of_summable_integral_norm hF hs]
  simp_rw [he]
  exact (e.trace L).tsum_eq

end Langlands.BaseChange.Unitary
