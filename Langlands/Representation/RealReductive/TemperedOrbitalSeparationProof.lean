import Langlands.Representation.RealReductive.CartanFourierCoefficientProof
import Langlands.Representation.RealReductive.TemperedOrbitalSeparationReduction
import Langlands.Representation.RealReductive.InvariantIntegralExtensionProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

theorem temperedOrbitalSeparation :
    TemperedOrbitalSeparationStatement.{u, v, w} R :=
  temperedOrbitalSeparation_of_extension_and_fourier invariantIntegralExtension (cartanFourierCoefficient R)

end Langlands.RealReductive
