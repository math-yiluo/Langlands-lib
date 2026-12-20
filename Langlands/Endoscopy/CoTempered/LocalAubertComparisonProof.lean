import Langlands.Endoscopy.CoTempered.AubertComparisonProof

/-! # The Aubert comparison for the local intertwining operator

This file proves `LocalAubertComparisonStatement`: the self-map of the packet table on an
induced representation with an Aubert model satisfies `OrdinaryProportionality` or
`ComponentwiseProportionality` with the operator of the model.
-/

namespace Langlands.Endoscopy.CoTempered

universe g r h u v w i o a

theorem localAubertComparison :
    LocalAubertComparisonStatement.{g, r, h, u, v, w, i, o, a} := by
  intro W _ _ K B D R x p z c U _ _ σ Rt M hM
  have hC := aubertComparison M
  rcases hM with hO | hC'
  · obtain ⟨O⟩ := hO
    exact Or.inl (hC.1 O)
  · obtain ⟨C⟩ := hC'
    obtain ⟨S, c', -, -, -, hS⟩ := hC.2 C
    exact Or.inr ⟨S, c', hS⟩

end Langlands.Endoscopy.CoTempered
