import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientDecayStatement
import Langlands.Representation.RealReductive.DiscreteSeriesExistenceStatement
import Langlands.Representation.RealReductive.RegularOrbitalWeightIntegrableStatement
import Langlands.Representation.RealReductive.EllipticOrbitalWeightStatement
import Langlands.Representation.RealReductive.SquareIntegrableCoefficientSelbergStatement

/-!
# Reduction of the orbital integrals of discrete series coefficients

The statement `DiscreteSeriesCoefficientOrbitalStatement` (absolute convergence of the
orbital integrals of a normalized inverse coefficient `b` of a discrete series at regular
elements, convergence and continuity of its conjugation integrals on the elliptic regular set,
and vanishing of its orbital integrals at nonelliptic regular elements) follows from five
inputs: the order-zero decay of discrete series coefficients
(`DiscreteSeriesCoefficientDecayStatement`), the existence statement for the discrete series
with its Harish-Chandra module and infinitesimal character
(`DiscreteSeriesExistenceStatement`), the convergence of the orbital integrals of the weight
`Ξ (1 + σ)^{-r}` at regular elements (`RegularOrbitalWeightIntegrableStatement`), the
conjugation integrals of that weight on the elliptic regular set
(`EllipticOrbitalWeightStatement`), and the vanishing of the orbital integrals of
square-integrable `K`-finite, `Z(𝔤_ℂ)`-finite coefficients at nonelliptic regular elements
(`SquareIntegrableCoefficientSelbergStatement`). This module states the implication.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The order-zero decay of discrete series coefficients, the existence statement for the
discrete series, the orbital and conjugation integrals of the weight `Ξ (1 + σ)^{-r}`, and the
vanishing of nonelliptic orbital integrals of square-integrable `Z(𝔤_ℂ)`-finite coefficients
imply the orbital statement for normalized inverse coefficients of discrete series. -/
def DiscreteSeriesCoefficientOrbitalReductionStatement : Prop :=
  DiscreteSeriesCoefficientDecayStatement.{u, v, w} R →
    DiscreteSeriesExistenceStatement.{u, v, w} R →
    RegularOrbitalWeightIntegrableStatement R →
    EllipticOrbitalWeightStatement R →
    SquareIntegrableCoefficientSelbergStatement.{u, v, w} R →
    DiscreteSeriesCoefficientOrbitalStatement.{u, v, w} R

end Langlands.RealReductive
