import Langlands.Representation.RealReductive.CompactCentreDerivedProductStatement
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationStatement
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesLowestKTypeStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The central character supplied by the discrete-series parametrization and the finite
central product of the connected slice reduce the lowest `K`-type theorem to the
semisimple theorem on its derived group. -/
def DiscreteSeriesLowestKTypeReductionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  DiscreteSeriesParametrizationStatement.{u, v, w} R →
  (∀ D : RealReductiveGroup 𝔸 (commutator R.zeroGroup),
    SemisimpleDiscreteSeriesLowestKTypeStatement.{u, v, w} D) →
  (∀ hR : R.IsInnerType, CompactCentreDerivedProductStatement (R.zeroReductive hR)) →
  DiscreteSeriesLowestKTypeStatement.{u, v, w} R

end Langlands.RealReductive
