import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalConjugationProof
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalXiIntegrableProof
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalXiMajorantReductionProof
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwiningReduction
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeNonvanishingReduction

/-! # Scalar opposite intertwining in the open Langlands chamber -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The opposite intertwiner in the open chamber is nonzero and is given by the absolutely
convergent scalar integral for every compact-finite inducing test vector. -/
theorem temperedOppositeIntertwining (R : RealReductiveGroup 𝔸 G) :
    TemperedOppositeIntertwiningStatement.{u, v, w} R := by
  have hB := oppositeRadicalXiMajorantReduction R (oppositeRadicalXiIntegrable R)
  exact temperedOppositeIntertwining_of_inputs R (oppositeRadicalConjugation R) hB
    (temperedOppositeNonvanishingReduction R hB)

end Langlands.RealReductive
