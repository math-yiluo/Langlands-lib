import Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterReductionProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The character of a discrete series modulo the split component is represented on
`⁰G` by a function continuous on the regular set and covariant under `Z(G) ∩ ⁰G`. -/
theorem discreteSeriesRegularCharacter
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] :
    DiscreteSeriesRegularCharacterStatement.{u, v, w} R :=
  discreteSeriesRegularCharacterReduction 𝔸 G R Langlands.Archimedean.harishChandraRegularCharacter

end Langlands.RealReductive
