import Langlands.Ngo.Hitchin.PointEvaluationStatement
import Langlands.Ngo.Hitchin.SectionCoordinates
import Langlands.Ngo.Hitchin.FirstJet

/-! # Geometry of evaluation at a rational mark -/

universe u

namespace Langlands.Ngo.Hitchin

/-- First-jet interpolation at a subscheme of length one gives smooth surjective
evaluation with geometrically irreducible fibres. -/
theorem pointEvaluation_proof : PointEvaluationStatement.{u} :=
  SectionCoordinates.of_firstJet firstJet

end Langlands.Ngo.Hitchin
