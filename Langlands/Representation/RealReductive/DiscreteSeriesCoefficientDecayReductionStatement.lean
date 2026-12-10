import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientDecayStatement
import Langlands.Representation.RealReductive.DiscreteSeriesExistenceStatement
import Langlands.Representation.RealReductive.SquareIntegrableCoefficientDecayStatement

/-!
# Reduction of the decay of discrete series coefficients

The decay of the `K`-finite matrix coefficients of an irreducible discrete series with
continuous scalar `A_G`-action (`DiscreteSeriesCoefficientDecayStatement`) follows from two
inputs: the existence statement for the discrete series, which supplies the Harish-Chandra
module and its infinitesimal character (`DiscreteSeriesExistenceStatement`), and
Harish-Chandra's Schwartz estimate for square-integrable `K`-finite, `Z(𝔤_ℂ)`-finite
coefficients (`SquareIntegrableCoefficientDecayStatement`). This module states the
implication.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- The existence statement for the discrete series and the Schwartz estimate for
square-integrable `K`-finite, `Z(𝔤_ℂ)`-finite coefficients imply the decay of the `K`-finite
coefficients of every irreducible discrete series with continuous scalar `A_G`-action. -/
def DiscreteSeriesCoefficientDecayReductionStatement : Prop :=
  DiscreteSeriesExistenceStatement.{u, v, w} R →
    SquareIntegrableCoefficientDecayStatement.{u, v, w} R →
    DiscreteSeriesCoefficientDecayStatement.{u, v, w} R

end Langlands.RealReductive
