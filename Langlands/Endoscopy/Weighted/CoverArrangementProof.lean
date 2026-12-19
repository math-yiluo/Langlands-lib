import Langlands.Endoscopy.Weighted.CoverArrangementReduction
import Langlands.Endoscopy.Weighted.CoverLeviTorusProof

/-!
# Euclidean realization of the simply connected Levi cover: proof
-/

namespace Langlands.Endoscopy.Weighted

universe u v w w'

/-- **Euclidean realization of the simply connected Levi cover** (Waldspurger 2009, §4.4,
p. 146). -/
theorem coverArrangement : CoverArrangementStatement.{u, v, w, w'} :=
  coverArrangement_of_coverLeviTorus coverLeviTorus

end Langlands.Endoscopy.Weighted
