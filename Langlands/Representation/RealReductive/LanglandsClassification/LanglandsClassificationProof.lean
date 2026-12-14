import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueProof
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientInjectiveProof
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientExhaustiveProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The kernel description, disjointness and exhaustion for real reductive groups of inner type. -/
theorem langlandsClassification (R : RealReductiveGroup 𝔸 G) :
    LanglandsClassificationStatement.{u, v, w} R :=
  ⟨langlandsQuotientUnique R, langlandsQuotientInjective R, langlandsQuotientExhaustive R⟩

end Langlands.RealReductive
