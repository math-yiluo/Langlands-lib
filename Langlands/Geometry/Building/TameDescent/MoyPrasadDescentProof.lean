import Langlands.Geometry.Building.KPConcaveMoyPrasadModelExistenceProof
import Langlands.Geometry.Building.KPConcaveMoyPrasadProductProof
import Langlands.Geometry.Building.TameDescent.FixedPointMoyPrasadAssembly

/-! # Moy–Prasad groups of the fixed-point group of a finite cyclic group -/

universe u

namespace Langlands.Geometry.Building

/-- KP Proposition 12.8.5: Moy–Prasad groups of the fixed-point group of a finite
cyclic group of tame order. -/
theorem fixedPointMoyPrasad : FixedPointMoyPrasadStatement.{u} :=
  fixedPointMoyPrasad_of_prerequisites depthMoyPrasadProduct
    unramifiedConcaveModelExistence

end Langlands.Geometry.Building
