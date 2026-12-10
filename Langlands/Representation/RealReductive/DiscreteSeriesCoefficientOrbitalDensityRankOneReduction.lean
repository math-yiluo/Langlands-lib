import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalDensityRankOneReductionStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalDensityReductionCore

/-! # Proof of the orbital-density reduction in split rank at most one -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- Specialize orbital separation at the split-rank bound and apply the coefficient
orbital-density argument to the resulting separation statement on `R`. -/
theorem discreteSeriesCoefficientOrbitalDensityRankOneReduction :
    DiscreteSeriesCoefficientOrbitalDensityRankOneReductionStatement.{u, v, w, w'} R := by
  intro hdecay _ hpair _ hseparation hrank
  exact discreteSeriesCoefficientOrbitalDensity_of_temperedOrbitalSeparation R
    hdecay hpair (hseparation hrank)

end Langlands.RealReductive
