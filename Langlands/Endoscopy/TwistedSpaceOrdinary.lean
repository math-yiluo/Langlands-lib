import Langlands.Endoscopy.TwistedSpaceExamples

namespace Langlands.Endoscopy.TwistedSpace

/-- With the identity twist, the chart at one recovers ordinary conjugation and its
orbital integral for the same quotient measure. -/
theorem ordinaryComparison : OrdinaryStatement := by
  intro G _ _ _ _ _ B h
  refine ⟨fun x => mul_one x, ?_, ?_⟩
  · apply ContinuousMulEquiv.ext
    intro x
    change (B.chart 1).symm (B.right 1 x) = x
    apply (B.chart 1).symm_apply_eq.mpr
    change 1 * x = x * 1
    rw [one_mul, mul_one]
  · intro a
    refine ⟨TraceFormula.twistedCentralizer_id a, ?_⟩
    intro μ m _ ν _ f
    exact ⟨Iff.rfl, rfl⟩

end Langlands.Endoscopy.TwistedSpace
