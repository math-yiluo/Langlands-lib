import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromScalarFormulas
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeCoefficientLimit
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwining

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The kernel of the opposite intertwiner is the largest proper submodule,
and its quotient represents every Langlands quotient of the given datum. -/
theorem langlandsQuotientUnique (R : RealReductiveGroup 𝔸 G) :
    LanglandsQuotientUniqueStatement.{u, v, w} R :=
  langlandsQuotientUniqueFromScalarFormulas (temperedOppositeIntertwining R)
    temperedOppositeCoefficientLimit

end Langlands.RealReductive
