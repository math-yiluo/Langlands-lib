import Langlands.Representation.RealReductive.LanglandsStandardFineStatement
import Langlands.Representation.RealReductive.TemperedEmbeddingStatement

/-! # Reduction of fine realization to tempered embedding -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The tempered embedding theorem suffices for fine realization of standard modules. -/
def LanglandsStandardFineReductionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  TemperedEmbeddingStatement.{u,v,w} → LanglandsStandardFineStatement.{u,v,w} R

end Langlands.RealReductive
