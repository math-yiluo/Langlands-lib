import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalDensityStatement
import Langlands.Representation.RealReductive.SplitRankOne

/-!
# Regular orbital density for discrete-series coefficients in split rank at most one

The split-rank restriction of `DiscreteSeriesCoefficientOrbitalDensityStatement` keeps
the compact central character condition and the quantification over orbital measures.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Regular orbital density for the sum of a restricted compact test and a normalized
inverse coefficient in a fixed compact central character, when every θ-stable Cartan
has split rank at most one modulo the central split Lie algebra. -/
def DiscreteSeriesCoefficientOrbitalDensityRankOneStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.HasSplitRankAtMostOne → DiscreteSeriesCoefficientOrbitalDensityStatement.{u, v, w, w'} R

end Langlands.RealReductive
