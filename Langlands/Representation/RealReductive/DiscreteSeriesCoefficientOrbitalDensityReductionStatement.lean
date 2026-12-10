import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientCharacterPairingStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientDecayStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalDensityStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalStatement
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterStatement
import Langlands.Representation.RealReductive.TemperedOrbitalSeparationStatement

/-! # Reduction of discrete-series coefficient orbital density -/

set_option autoImplicit false

namespace Langlands.RealReductive

open scoped Langlands.RealReductive

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Discrete-series coefficient decay, regular characters, character pairing and orbital
integrals, together with tempered orbital separation, imply discrete-series coefficient
orbital density. -/
def DiscreteSeriesCoefficientOrbitalDensityReductionStatement
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  DiscreteSeriesCoefficientDecayStatement.{u, v, w} R →
  DiscreteSeriesRegularCharacterStatement.{u, v, w} R →
  DiscreteSeriesCoefficientCharacterPairingStatement.{u, v, w, w'} R →
  DiscreteSeriesCoefficientOrbitalStatement.{u, v, w} R →
  TemperedOrbitalSeparationStatement.{u, v, w'} R →
  DiscreteSeriesCoefficientOrbitalDensityStatement.{u, v, w, w'} R

end Langlands.RealReductive
