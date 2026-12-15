import Langlands.Representation.RealReductive.KFiniteMultiplierLimitProof
import Langlands.Representation.RealReductive.RegularOrbitalApproximationProof
import Langlands.Representation.RealReductive.RegularizedMeasureOrbitalReductionProof
import Langlands.Representation.RealReductive.TemperedOrbitalSeparationProof

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The orbital integrals of a test function with the traces of a central measure on `K`. -/
theorem regularizedMeasureOrbital (R : RealReductiveGroup 𝔸 G) :
    RegularizedMeasureOrbitalStatement.{u, v, w} R := by
  let : MeasurableSpace (⊤ : Subgroup G) := borel _
  let : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
  exact regularizedMeasureOrbitalReduction R (temperedOrbitalSeparation R)
    (kFiniteMultiplierLimit R) (regularOrbitalApproximation R)

end Langlands.RealReductive
