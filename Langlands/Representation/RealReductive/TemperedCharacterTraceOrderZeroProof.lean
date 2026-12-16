import Langlands.Representation.RealReductive.TemperedCharacterTraceOrderZeroReductionProof
import Langlands.Representation.RealReductive.TemperedCharacterWeightIntegrableProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- The trace formula for continuous two-sided `K`-finite functions with all order-zero
seminorms finite, including absolute convergence of the integrals. -/
theorem temperedCharacterTraceOrderZero :
    TemperedCharacterTraceOrderZeroStatement.{u, v, w} R :=
  temperedCharacterTraceOrderZeroReduction.{u, v, w} R
    (RealReductiveGroup.temperedCharacterWeightIntegrable.{u, v, w} R)

end Langlands.RealReductive
