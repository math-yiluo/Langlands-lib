import Langlands.Endoscopy.Weighted.StableTower

/-! # Transport of stable subtraction along matched towers -/

namespace Langlands.Endoscopy.Weighted.StableTower

universe u v w z

/-- A scalar comparison of the trivial-character inputs survives stable subtraction
when the matching preserves the index and carries the scalar to each child. -/
theorem transport : TransportStatement.{u,v,w,z} := by
  intro α β D C R a J K hmatch hinput i
  induction i using (measure D.dim).wf.induction with
  | h i ih =>
    intro j hij
    obtain ⟨e, he⟩ := hmatch i j hij
    rw [D.stable_eq, C.stable_eq, hinput i j hij, mul_sub, Finset.mul_sum]
    refine congrArg (a i j * K j - ·) (Fintype.sum_equiv e _ _ ?_)
    intro s
    obtain ⟨hchild, hindex, hscalar⟩ := he s
    rw [ih (D.child i s) (D.decrease i s) (C.child j (e s)) hchild, hindex, hscalar,
      mul_left_comm]

end Langlands.Endoscopy.Weighted.StableTower
