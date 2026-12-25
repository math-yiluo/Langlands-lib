import Langlands.Endoscopy.SimultaneousTransfer.LocalDiagram

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u w

/-- Assemble the three kinds of orbital row comparisons, choosing the
matching rows at a proper pair before considering its occurrences. -/
theorem localRowComparison : LocalRowComparisonStatement.{u,w} := by
  intro F _ _ _ _ _ laws Z h A low
  constructor
  · rintro e a ⟨c, hc, rfl⟩
    exact (Z.main e).top laws c (h.top e c hc)
  · intro p i hi
    refine ⟨(Z.lower p i hi).rows, (Z.lower p i hi).isTransfer laws.toDescentLaws
      (low p i hi), ?_⟩
    rintro e r rfl a ⟨c, hc, rfl⟩
    obtain ⟨g, k, act⟩ := h.action e r p hi c hc
    exact (Z.main e).relevant laws (Z.lower p _ hi) (Z.sourceLevi p) (Z.targetLevi e r)
      c (h.relevant e r p hi) g k act
  · intro e r
    exact (Z.main e).irrelevant laws (Z.other e r) (h.irrelevant e r)

end Langlands.Endoscopy.SimultaneousTransfer
