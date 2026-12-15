import Langlands.Representation.RealReductive.ConnectedCharacterWeight
import Langlands.Representation.RealReductive.TemperedOrbitalSeparationProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w w'

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

theorem discreteSeriesCoefficientOrbitalDensity :
    DiscreteSeriesCoefficientOrbitalDensityStatement.{u, v, w, w'} R :=
  R.orbitalDensity_of_separation (temperedOrbitalSeparation R)

end Langlands.RealReductive
