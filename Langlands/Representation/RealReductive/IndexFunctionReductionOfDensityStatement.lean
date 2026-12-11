import Langlands.Representation.RealReductive.IndexDensityStatement
import Langlands.Representation.RealReductive.IndexFunctionReductionStatement

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The index density formula and its regularity properties imply the index-function reduction
for coefficient representations in the same universe as the density statement. -/
def IndexFunctionReductionOfDensityStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  IndexDensityStatement.{u, v, w₂} R → IndexFunctionReductionStatement.{u, v, w, w₂} R

end Langlands.RealReductive
