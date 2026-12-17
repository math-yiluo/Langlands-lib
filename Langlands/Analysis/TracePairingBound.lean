import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.TraceClassHilbertSchmidtProof
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Bounds and measurability of the pairing with a trace-class operator -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory
open scoped InnerProductSpace

namespace Langlands.Analysis.OperatorIdeals

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A trace-class operator together with an upper bound for the norm of
the trace pairing on the algebra of bounded operators. -/
def HasTracePairingBound (S : H →L[ℂ] H) (c : ℝ) : Prop :=
  IsTraceClass S ∧ 0 ≤ c ∧ ∀ T : H →L[ℂ] H, ‖operatorTrace (T ∘L S)‖ ≤ ‖T‖ * c

/-- A product with an adjoint admits the product of the two Hilbert–Schmidt
norms as a bound. The two factors may have a different source from target. -/
theorem HasTracePairingBound.of_hilbertSchmidt {ι : Type*} (b : HilbertBasis ι ℂ F)
    (X Z : F →L[ℂ] H) (hX : IsHilbertSchmidt X) (hZ : IsHilbertSchmidt Z) :
    HasTracePairingBound (X ∘L Z.adjoint) (hilbertSchmidtNormIn b X * hilbertSchmidtNormIn b Z) := by
  have hz := isHilbertSchmidt_adjoint Z hZ
  refine ⟨hilbertSchmidtProductTraceClass H F Z.adjoint X hz hX, by
    unfold hilbertSchmidtNormIn; positivity, ?_⟩
  intro T
  have hs (U : F →L[ℂ] H) (hU : IsHilbertSchmidt U) : Summable fun i => ‖U (b i)‖ ^ 2 := by
    obtain ⟨κ,d,hd⟩ := hU
    exact (hilbertSchmidtBasisIndependence F H κ ι U d b).1.mp hd
  obtain ⟨κ,d,_⟩ := exists_hilbertBasis ℂ H
  have ht := isHilbertSchmidt_postcomp X T hX
  have hc := hilbertSchmidtProductTraceClass H F Z.adjoint (T.comp X) hz ht
  have hp := hilbertSchmidtProductTrace F H ι κ (T.comp X) Z.adjoint b d ht hz
  change ‖operatorTrace ((T.comp X).comp Z.adjoint)‖ ≤ _
  rw [(operatorTraceBasis H _ κ d hc).2, ← hp.2.2, traceIn]
  apply (norm_tsum_le_tsum_norm hp.1).trans
  refine hp.1.tsum_le_of_sum_le fun s => ?_
  calc
    _ ≤ ∑ i ∈ s, ‖T‖ * (‖X (b i)‖ * ‖Z (b i)‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [← mul_assoc, mul_comm _ ‖Z (b i)‖]
      exact mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg T)
      apply (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖X (b i)‖) (fun i => ‖Z (b i)‖)).trans
      exact mul_le_mul (Real.sqrt_le_sqrt ((hs X hX).sum_le_tsum s (fun _ _ => sq_nonneg _)))
        (Real.sqrt_le_sqrt ((hs Z hZ).sum_le_tsum s (fun _ _ => sq_nonneg _)))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem IsTraceClass.exists_tracePairingBound {S : H →L[ℂ] H} (hS : IsTraceClass S) :
    ∃ c, HasTracePairingBound S c := by
  obtain ⟨X,Y,hX,hY,rfl⟩ := traceClassFactorization H S hS
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H
  have h := HasTracePairingBound.of_hilbertSchmidt b X Y.adjoint hX (isHilbertSchmidt_adjoint Y hY)
  rw [ContinuousLinearMap.adjoint_adjoint] at h
  exact ⟨_,h⟩

/-- Weak measurability is enough when one factor is fixed and trace class.
No separability hypothesis on the Hilbert space is needed. -/
theorem IsTraceClass.aestronglyMeasurable_trace_comp {S : H →L[ℂ] H} (hS : IsTraceClass S)
    {E : Type*} [MeasurableSpace E] {μ : Measure E} {T : E → H →L[ℂ] H}
    (hT : ∀ y z, AEStronglyMeasurable (fun x => ⟪y,T x z⟫_ℂ) μ) :
    AEStronglyMeasurable (fun x => operatorTrace (T x ∘L S)) μ := by
  obtain ⟨ι,b,hb⟩ := isHilbertSchmidt_of_isTraceClass S hS
  let s := Function.support (fun i => ‖S (b i)‖ ^ 2)
  have : Countable s := hb.countable_support.to_subtype
  have he (x : E) : operatorTrace (T x ∘L S) = ∑' i : s, ⟪b i.val,T x (S (b i.val))⟫_ℂ := by
    rw [(operatorTraceBasis H _ ι b (isTraceClass_postcomp S (T x) hS)).2, traceIn]
    symm
    refine tsum_subtype_eq_of_support_subset (s := s) (f := fun i => ⟪b i,T x (S (b i))⟫_ℂ) ?_
    intro i hi
    change ‖S (b i)‖ ^ 2 ≠ 0
    have hn : S (b i) ≠ 0 := by
      intro hz
      apply hi
      simp [hz]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hn)
  simp_rw [he]
  exact AEStronglyMeasurable.tsum fun i => hT (b i.val) (S (b i.val))

end Langlands.Analysis.OperatorIdeals
