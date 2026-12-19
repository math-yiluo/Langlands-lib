import Langlands.Endoscopy.Weighted.IntegralFixed
import Langlands.Endoscopy.Weighted.IntegralFixedReductionProof
import Langlands.Endoscopy.Weighted.IntegralFixedCosetProof
import Langlands.Geometry.Building.TameDescent.FiniteFixedReductiveProof

/-! # Reductive integral model of the neutral fixed group and fixed hyperspecial cosets -/

universe u

namespace Langlands.Endoscopy.Weighted

/-- **Waldspurger, Lemma 5.5 and Lemma 5.7(i).** Proof of `IntegralFixedStatement`: the
reduction `integralFixedReduction` applied to the reductivity of neutral fixed groups over
fields (`finiteFixedReductive`, after Prasad–Yu, Theorem 2.1) and to the fixed-coset assertion
(`integralFixedCoset`). -/
theorem integralFixed : IntegralFixedStatement.{u} :=
  integralFixedReduction Langlands.Geometry.Building.finiteFixedReductive integralFixedCoset

end Langlands.Endoscopy.Weighted
