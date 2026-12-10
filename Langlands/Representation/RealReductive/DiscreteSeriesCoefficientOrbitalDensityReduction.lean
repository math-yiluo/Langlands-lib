import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalDensityReductionCore
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalDensityReductionStatement

/-! # Proof of the orbital-density reduction for discrete-series coefficients -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- Apply tempered orbital separation to the sum of the test function and the normalized
inverse coefficient on the norm-one group. -/
theorem discreteSeriesCoefficientOrbitalDensityReduction :
    DiscreteSeriesCoefficientOrbitalDensityReductionStatement.{u, v, w, w'} R := by
  intro hdecay _ hpair _ hseparation
  exact discreteSeriesCoefficientOrbitalDensity_of_temperedOrbitalSeparation R hdecay hpair hseparation

end Langlands.RealReductive
