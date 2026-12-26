import Langlands.Stabilization.Spectral.AdelicTraceReduction
import Langlands.Stabilization.Spectral.AdelicProperComparisonProof

/-! # Cancellation and level independence of the trace difference -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped Classical

namespace Langlands.Stabilization.Spectral

universe v w v' w' u

theorem adelicTraceReduction : AdelicTraceReductionStatement.{v,w,v',w',u} := by
  intro hd F _ _ G _ _ _ D K ram I S B N h H hg t _ disc V hV f hf E hw hi
  have hp := (adelicProperComparison hd E.proper (hw hg) hi).2.2
  have ht := ((adelicDiscreteDecomposition B N h).2.2.1 V hV).2 f hf
  constructor
  · unfold AdelicEndoscopicFamily.TraceExpansion.difference
      AdelicEndoscopicFamily.TraceExpansion.discreteDifference
    rw [E.invariant_eq, hp]
    simp only [E.stable_eq, mul_add, Finset.sum_add_distrib, add_sub_add_right_eq_sub]
  · unfold AdelicEndoscopicFamily.TraceExpansion.discreteDifference
      AdelicEndoscopicFamily.distribution
    rw [ht.1.tsum_eq]
    refine congrArg (disc f - ·) ?_
    refine Eq.trans ?_ (Finset.sum_attach _ _)
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (B.weight j.val * ·) ((ht.2 j.val j.property).2 (E.g j) (E.matchesAt j)).symm

end Langlands.Stabilization.Spectral
