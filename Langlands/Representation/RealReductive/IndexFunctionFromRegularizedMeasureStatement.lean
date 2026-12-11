import Langlands.Representation.RealReductive.IndexDensityStatement
import Langlands.Representation.RealReductive.IndexFunctionExistenceStatement
import Langlands.Representation.RealReductive.IndexMeasureTraceStatement
import Langlands.Representation.RealReductive.RegularizedMeasureExistenceStatement

/-!
# Index functions from regularized central measures

The existence of index functions follows from three inputs: the existence of smooth
bi-`K`-finite functions with the traces of a central measure `φ dk` on `K`
(`RegularizedMeasureExistenceStatement`), the trace of the index measure `φ_E dk`
(`IndexMeasureTraceStatement`) and the description of the index density
(`IndexDensityStatement`). Together they give `IndexFunctionExistenceStatement`.
-/

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Index functions from regularized central measures.** For `R`, the existence of smooth
bi-`K`-finite functions with the traces of a central measure on `K`
(`RegularizedMeasureExistenceStatement`), the trace of the index measure
(`IndexMeasureTraceStatement`) and the description of the index density
(`IndexDensityStatement`) imply the existence of index functions
(`IndexFunctionExistenceStatement`). The universe levels are those of `𝔸`, of `G`, of the
Hilbert spaces and of the representation `E` of `K`. -/
def IndexFunctionFromRegularizedMeasureStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  RegularizedMeasureExistenceStatement.{u, v, w} R →
  IndexMeasureTraceStatement.{u, v, w, w₂} R →
  IndexDensityStatement.{u, v, w₂} R →
  IndexFunctionExistenceStatement.{u, v, w, w₂} R

end Langlands.RealReductive
