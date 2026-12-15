import Langlands.Representation.Aubert.Twisted.Orientation

namespace Langlands.Aubert.Twisted

/-- Swapping the two removed roots reverses the top orientation. -/
theorem twoRootOrientation : TwoRootOrientationStatement := by
  let a := Equiv.swap (0 : Fin 2) 1
  let s := Finset.univ \ (∅ : Finset (Fin 2))
  have count : inversionCount a s = 1 := by decide +revert
  refine ⟨count, ?_⟩
  intro z
  change (-1 : ℂ) ^ inversionCount a s * z = -z
  rw [count, pow_one, neg_one_mul]

end Langlands.Aubert.Twisted
