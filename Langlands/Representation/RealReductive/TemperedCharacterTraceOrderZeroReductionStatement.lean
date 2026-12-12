import Langlands.Representation.RealReductive.TemperedCharacterTraceOrderZeroStatement
import Langlands.Representation.RealReductive.TemperedCharacterWeightIntegrableStatement

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Reduction of the order-zero trace identity to weighted integrability of the character,
with the same group, measurable structure and representation universe. -/
def TemperedCharacterTraceOrderZeroReductionStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  TemperedCharacterWeightIntegrableStatement.{u, v, w} R →
    TemperedCharacterTraceOrderZeroStatement.{u, v, w} R

end Langlands.RealReductive
