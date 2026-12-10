import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientCharacterPairingStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientDecayStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalDensityRankOneStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalStatement
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterStatement
import Langlands.Representation.RealReductive.TemperedOrbitalSeparationRankOneStatement

/-! # Reduction of discrete-series coefficient orbital density in split rank at most one -/

set_option autoImplicit false

namespace Langlands.RealReductive

open scoped Langlands.RealReductive

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Discrete-series coefficient decay, regular characters, character pairing and orbital
integrals, together with tempered orbital separation in split rank at most one, imply
discrete-series coefficient orbital density in split rank at most one. -/
def DiscreteSeriesCoefficientOrbitalDensityRankOneReductionStatement
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  DiscreteSeriesCoefficientDecayStatement.{u, v, w} R →
  DiscreteSeriesRegularCharacterStatement.{u, v, w} R →
  DiscreteSeriesCoefficientCharacterPairingStatement.{u, v, w, w'} R →
  DiscreteSeriesCoefficientOrbitalStatement.{u, v, w} R →
  TemperedOrbitalSeparationRankOneStatement.{u, v, w'} R →
  DiscreteSeriesCoefficientOrbitalDensityRankOneStatement.{u, v, w, w'} R

end Langlands.RealReductive
