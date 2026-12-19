import Langlands.Endoscopy.Weighted.CentralizerModelReductionProof
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.Geometry.Building.ReductiveModelTorusProof
import Langlands.Endoscopy.Weighted.IntegralFixedReductionProof
import Langlands.Endoscopy.Weighted.IntegralFixedCosetProof
import Langlands.Geometry.Building.TameDescent.FiniteFixedReductiveProof

/-! # Good position of the connected centralizer of a prime-to-`p` twisted Levi point -/

namespace Langlands.Endoscopy.Weighted

universe u v w

/-- Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.3, p. 142: the connected
centralizer of a prime-to-`p` point of the twisted Levi coset is in good position. -/
theorem centralizerModel : CentralizerModelStatement.{u, v, w} :=
  centralizerModelReduction
    (integralFixedReduction Langlands.Geometry.Building.finiteFixedReductive integralFixedCoset)
    fixedLeviCentralizer Langlands.Geometry.Building.reductiveModelTorus

end Langlands.Endoscopy.Weighted
