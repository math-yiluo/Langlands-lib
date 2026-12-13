import Langlands.Representation.RealReductive.InductionBasicProof
import Langlands.Representation.RealReductive.LanglandsDecompositionProof
import Langlands.Representation.RealReductive.LanglandsClassification.InducedClosedChamberGrowthProof
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsDisjointnessFromInputs
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeCoefficientLimit
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwining

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Langlands quotients are equivalent exactly when their data are conjugate
under the maximal compact subgroup. -/
theorem langlandsQuotientInjective (R : RealReductiveGroup 𝔸 G) :
    LanglandsQuotientInjectiveStatement.{u, v, w} R :=
  langlandsDisjointnessFromInputs langlandsDecomposition inductionBasicStatement
    (temperedOppositeIntertwining R) temperedOppositeCoefficientLimit inducedClosedChamberGrowth

end Langlands.RealReductive
