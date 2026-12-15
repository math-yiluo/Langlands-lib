import Langlands.Endoscopy.TwistedSpaceExamples

namespace Langlands.Endoscopy.TwistedSpace

open BaseChange

/-- The chart at one realizes the cyclic twisted space with its σ-orbital integral. -/
theorem cyclicGL : CyclicGLStatement := by
  intro F _ _ E _ _ _ _ _ σ l n _ _ _hcyclic B h
  refine ⟨fun x => mul_one x, ?_, ?_⟩
  · apply MulEquiv.ext
    intro x
    change (B.chart 1).symm (B.right 1 x) = entrywiseAut σ n x
    apply (B.chart 1).symm_apply_eq.mpr
    change 1 * entrywiseAut σ n x = entrywiseAut σ n x * 1
    rw [one_mul, mul_one]
  · intro a
    refine ⟨rfl, ?_⟩
    intro μ m _ ν _hcompat f
    exact ⟨Iff.rfl, rfl⟩

end Langlands.Endoscopy.TwistedSpace
