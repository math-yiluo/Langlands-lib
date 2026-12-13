import Langlands.AllFieldBZ.Representation.Classification.TemperedExponentCriterionProof
import Langlands.AllFieldBZ.Representation.Classification.TemperedProductReduction
import Langlands.AllFieldBZ.Representation.Classification.TemperedProductPreservationStatement

namespace Langlands.AllFieldBZ.Classification

theorem temperedProductPreservation :
    TemperedProductPreservationStatement := by
  intro F _ _ _ _ n hn B V _ _ σ T h
  exact temperedProductReduction glTemperedExponentCriterion (LocalFieldPackage.ofField F) T
    n hn B V σ (fun i => (h i).2)

end Langlands.AllFieldBZ.Classification
