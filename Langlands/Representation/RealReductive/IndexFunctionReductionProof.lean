import Langlands.Representation.RealReductive.IndexDensityProof
import Langlands.Representation.RealReductive.IndexFunctionReductionOfDensityProof

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The index function identities follow from the trace, existence and orbital
statements in the presence of elliptic regular elements. -/
theorem indexFunctionReduction (R : RealReductiveGroup 𝔸 G) :
    IndexFunctionReductionStatement.{u, v, w, w₂} R :=
  indexFunctionReductionOfDensity R (indexDensity_trace_mul_det.{u, v, w₂} R)

end Langlands.RealReductive
