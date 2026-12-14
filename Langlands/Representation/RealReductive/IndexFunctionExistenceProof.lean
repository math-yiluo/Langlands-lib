import Langlands.Representation.RealReductive.RegularizedMeasureExistenceProof
import Langlands.Representation.RealReductive.IndexFunctionFromRegularizedMeasureProof
import Langlands.Representation.RealReductive.IndexMeasureTraceProof
import Langlands.Representation.RealReductive.IndexDensityProof

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A test function supported near `K` whose traces give the Dolbeault index. -/
theorem indexFunctionExistence (R : RealReductiveGroup 𝔸 G) :
    IndexFunctionExistenceStatement.{u, v, w, w₂} R :=
  indexFunctionFromRegularizedMeasure R (regularizedMeasureExistence R)
    (indexMeasureTrace R) (indexDensity_trace_mul_det R)

end Langlands.RealReductive
