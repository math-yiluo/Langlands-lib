import Langlands.Representation.RealReductive.DiscreteSeriesCompactCartanCharacterStatement
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationStatement

/-! # The compact Cartan character formula from the parametrization of discrete series -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- For every linear real reductive group, the parametrization of the discrete series of a
connected `⁰G` (`DiscreteSeriesParametrizationStatement`) implies Harish-Chandra's character
formula on a compact Cartan subgroup for the discrete series of `G` modulo `A_G`
(`DiscreteSeriesCompactCartanCharacterStatement`). -/
def DiscreteSeriesCompactCartanCharacterReductionStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup],
    DiscreteSeriesParametrizationStatement.{u, v, w} R →
      DiscreteSeriesCompactCartanCharacterStatement.{u, v, w} R

end Langlands.RealReductive
