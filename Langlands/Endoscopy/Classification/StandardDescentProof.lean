import Langlands.Endoscopy.Classification.StandardDegree

/-! # Descent by standard degree for classical groups -/

namespace Langlands.Endoscopy.Classification

universe u

/-- Standard degree orders all classical families for induction and decreases
on the residual index and on each general linear block of a proper Levi. -/
theorem standardDescent (Q : Type u) : StandardDescentStatement Q := by
  refine ⟨(measure (Index.degree (Q := Q))).wf, ?_⟩
  intro G M
  have hs : 0 < M.blocks.sum := List.sum_pos M.blocks M.positive M.nonempty
  have hd : M.blocks.sum < 2 * M.blocks.sum := by
    rw [two_mul]
    exact Nat.lt_add_of_pos_right hs
  constructor
  · unfold Index.Smaller
    rw [M.balance]
    exact Nat.lt_add_of_pos_right (hs.trans hd)
  · intro k hk
    rw [M.balance]
    exact (List.le_sum_of_mem hk).trans_lt (hd.trans_le (Nat.le_add_left _ _))

end Langlands.Endoscopy.Classification
