import Langlands.Representation.RealReductive.CompactCartanExponentialStatement
import Langlands.Representation.RealReductive.CompactCentreDerivedProductStatement
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesParametrizationStatement

/-! # Reduction of discrete series parametrization to the semisimple case -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- On the connected norm-one group, discrete series parametrization follows
from the compact central product and the parametrization on its semisimple
derived group, using exponential surjectivity on their compact Cartans. -/
def DiscreteSeriesParametrizationReductionStatement (R : RealReductiveGroup A G) : Prop :=
  (∀ hR : R.IsInnerType, CompactCentreDerivedProductStatement (R.zeroReductive hR)) →
    (∀ hR : R.IsInnerType, CompactCartanExponentialStatement (R.zeroReductive hR)) →
    (∀ D : RealReductiveGroup A (commutator R.zeroGroup),
      CompactCartanExponentialStatement D) →
    (∀ D : RealReductiveGroup A (commutator R.zeroGroup),
      SemisimpleDiscreteSeriesParametrizationStatement.{u, v, w} D) →
    DiscreteSeriesParametrizationStatement.{u, v, w} R

end Langlands.RealReductive
