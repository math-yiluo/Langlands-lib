import Langlands.Representation.RealReductive.HermitianEllipticRegularProof
import Langlands.Representation.RealReductive.IndexFunctionExistenceProof
import Langlands.Representation.RealReductive.IndexFunctionReductionProof
import Langlands.Representation.RealReductive.IndexMeasureTraceProof
import Langlands.Representation.RealReductive.RegularizedMeasureOrbitalProof

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- Index functions with prescribed support, Dolbeault traces and regular orbital integrals. -/
theorem indexFunction :
    IndexFunctionStatement.{u, v, w, w₂} R := by
  intro hR
  exact indexFunctionReduction R (indexMeasureTrace R) (indexFunctionExistence R)
    (regularizedMeasureOrbital R) (hermitianEllipticRegular R hR) hR

end Langlands.RealReductive
