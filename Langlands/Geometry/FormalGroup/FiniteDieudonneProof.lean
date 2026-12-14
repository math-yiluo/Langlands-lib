import Langlands.Geometry.FormalGroup.FiniteDieudonneRealization
import Langlands.Geometry.FormalGroup.DieudonneCovectorAffineReconstructionProof

/-! # Finite Dieudonné theory over perfect fields -/

universe u
namespace Langlands
open DieudonneCovectors FiniteDieudonneModule

/-- The primitive Witt covectors give a single family with all four comparisons. -/
theorem finiteDieudonne : FiniteDieudonneStatement.{u} := by
  intro p hp
  refine ⟨fun k _ _ _ => realization (primitiveAffinePointReconstruction p k), ?_, ?_, ?_, ?_⟩
  · intro k _ _ _
    exact realization_frobenius (primitiveAffinePointReconstruction p k)
  · intro k _ _ _
    exact realization_dual (primitiveAffinePointReconstruction p k)
  · intro k K _ _ _ _ _ _ _
    exact realization_baseChange (primitiveAffinePointReconstruction p k)
      (primitiveAffinePointReconstruction p K)
  · intro k _ _ _
    exact realization_cotangent (primitiveAffinePointReconstruction p k)

end Langlands
