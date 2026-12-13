import Langlands.Representation.RealReductive.RegularizedMeasureFromMultiplierProof
import Langlands.Representation.RealReductive.KFiniteMultiplierProof
import Langlands.Representation.RealReductive.TraceAdditivityProof

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Regularize a central `K`-finite density with traces supported at one Casimir value. -/
theorem regularizedMeasureExistence (R : RealReductiveGroup 𝔸 G) :
    RegularizedMeasureExistenceStatement.{u, v, w} R := by
  let _ : MeasurableSpace (⊤ : Subgroup G) := borel _
  let _ : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
  exact regularizedMeasureFromMultiplier R (kFiniteMultiplier R) (traceAdditivity R)

end Langlands.RealReductive
