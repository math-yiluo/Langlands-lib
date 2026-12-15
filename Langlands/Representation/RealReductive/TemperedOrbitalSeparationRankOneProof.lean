import Langlands.Representation.RealReductive.CartanFourierCoefficientRankOneProof
import Langlands.Representation.RealReductive.TemperedOrbitalSeparationRankOneReduction
import Langlands.Representation.RealReductive.InvariantIntegralExtensionRankOneProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

theorem temperedOrbitalSeparationRankOne :
    TemperedOrbitalSeparationRankOneStatement.{u, v, w} R := by
  refine temperedOrbitalSeparationRankOne_of_smoothCartanExtensions ?_ (cartanFourierCoefficientRankOne R)
  intro hR hRank d μ hμ f hf h hθ P hP μH _ _ ν hComp hhigher
  obtain ⟨F, hF, hAgree, -, -⟩ := invariantIntegralExtensionRankOne A G R hR hRank h hθ P hP d μ μH ν hComp f hf hhigher
  exact ⟨F, hF, hAgree⟩

end Langlands.RealReductive
