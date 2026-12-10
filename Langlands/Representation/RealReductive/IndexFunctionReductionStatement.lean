import Langlands.Representation.RealReductive.IndexFunctionExistenceStatement
import Langlands.Representation.RealReductive.IndexFunctionStatement
import Langlands.Representation.RealReductive.IndexMeasureTraceStatement
import Langlands.Representation.RealReductive.RegularizedMeasureOrbitalStatement

/-!
# Index functions from their traces

The orbital integrals of index functions follow from their traces. The trace identity
`IndexMeasureTraceStatement`, the existence statement `IndexFunctionExistenceStatement` and
`RegularizedMeasureOrbitalStatement` together give `IndexFunctionStatement`. This uses an
elliptic regular element, which is a hypothesis here.
-/

namespace Langlands.RealReductive

open Langlands.Archimedean

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Reduction of the index function statement.** For `R`, the trace identity of the index
measure (`IndexMeasureTraceStatement`), the existence of functions with the index traces
(`IndexFunctionExistenceStatement`) and the orbital integrals of functions with the traces
of a central measure on `K` (`RegularizedMeasureOrbitalStatement`) imply
`IndexFunctionStatement`. The implication also assumes that `G` has an elliptic regular
element whenever `R.harishChandraPair` has a Hermitian grading. -/
def IndexFunctionReductionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  IndexMeasureTraceStatement.{u, v, w, w₂} R →
  IndexFunctionExistenceStatement.{u, v, w, w₂} R →
  RegularizedMeasureOrbitalStatement.{u, v, w} R →
  (Nonempty (HermitianGrading R.harishChandraPair) → ∃ γ : G, R.IsEllipticRegular γ) →
  IndexFunctionStatement.{u, v, w, w₂} R

end Langlands.RealReductive
