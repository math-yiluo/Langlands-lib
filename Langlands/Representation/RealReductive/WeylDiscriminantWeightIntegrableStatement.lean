import Langlands.Representation.RealReductive.Regular
import Langlands.Representation.RealReductive.SphericalFunction

noncomputable section

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- The reciprocal Weyl denominator on the norm-one group has finite integral
against a sufficiently rapidly decreasing Harish-Chandra weight. This geometric
estimate is motivated by the uniform orbital bound in Harish-Chandra, *Discrete
series for semisimple Lie groups II* (1966), Theorem 5, printed p. 32. -/
def WeylDiscriminantWeightIntegrableStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  R.IsInnerType →
  ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
    ∃ r : ℝ, 0 ≤ r ∧
      (∫⁻ x : R.zeroGroup, ENNReal.ofReal (RealReductiveGroup.sphericalXi d (x : G) *
        (1 + R.cartanLength (x : G)) ^ (-r)) *
        (ENNReal.ofReal (Real.sqrt |R.weylDiscriminant (x : G)|))⁻¹ ∂μ) < ∞

end Langlands.RealReductive
