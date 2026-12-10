import Langlands.Representation.RealReductive.DiscreteSeriesHilbertCoefficientsStatement

/-! # The Hilbert coefficient test for Borel Haar measures -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace G]
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- The Hilbert coefficient comparison for compatible Borel structures on the ambient
group and the norm-one group. -/
def DiscreteSeriesHilbertCoefficientsBorelStatement : Prop :=
  BorelSpace G → DiscreteSeriesHilbertCoefficientsStatement.{u, v, w} R

end Langlands.RealReductive
