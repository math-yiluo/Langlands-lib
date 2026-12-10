import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientCharacterPairingStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientDecayStatement
import Langlands.Representation.RealReductive.TemperedCharacterWeightIntegrableStatement
import Langlands.Representation.RealReductive.TemperedCharacterTraceOrderZeroStatement
import Langlands.Representation.RealReductive.XiSquareWeightIntegrableStatement

/-!
# Reduction of the pairing of discrete series coefficients with tempered characters

The pairing statement `DiscreteSeriesCoefficientCharacterPairingStatement` (integrability of
`b Θ` for a normalized inverse coefficient `b` of a discrete series and a regular character
`Θ` of a tempered representation, and vanishing of `∫ b Θ` when the tempered representation
is not a discrete series) follows from four inputs: the order-zero decay of discrete series
coefficients (`DiscreteSeriesCoefficientDecayStatement`), the integrability of tempered
characters against the weight `Ξ (1 + σ)^{-r}` (`TemperedCharacterWeightIntegrableStatement`),
the trace formula for tempered characters on functions with finite order-zero seminorms
(`TemperedCharacterTraceOrderZeroStatement`), and the integrability of `Ξ² (1 + σ)^{-r}` on
`⁰G` (`XiSquareWeightIntegrableStatement`). This module states the implication.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- The order-zero decay of discrete series coefficients, the weighted integrability and the
order-zero trace formula of tempered characters, and the integrability of `Ξ² (1 + σ)^{-r}`
imply the pairing statement for discrete series coefficients and tempered characters. -/
def DiscreteSeriesCoefficientCharacterPairingReductionStatement : Prop :=
  DiscreteSeriesCoefficientDecayStatement.{u, v, w} R →
    TemperedCharacterWeightIntegrableStatement.{u, v, w'} R →
    TemperedCharacterTraceOrderZeroStatement.{u, v, w'} R →
    XiSquareWeightIntegrableStatement R →
    DiscreteSeriesCoefficientCharacterPairingStatement.{u, v, w, w'} R

end Langlands.RealReductive
