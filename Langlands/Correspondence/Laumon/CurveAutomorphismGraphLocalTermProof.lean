import Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTermPointReductionProof
import Langlands.Correspondence.Laumon.CurveAutomorphismGraphPointLocalTermProof

/-!
# Local terms of a curve automorphism are lengths of its fixed scheme

The one-point local term formula, applied to each point of an open and closed part of the fixed
locus, gives the local term formula on the whole part.
-/

universe u

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **The local terms of an automorphism of a curve are intersection multiplicities**
(Raynaud 1965, §4, p. 136, the remark after formula (4)). The local term of the trace class of
the graph correspondence of `σ ≠ 1`, with constant coefficients `ℚ̄_ℓ` and their canonical
coefficient map, on an open and closed part `B` of the fixed locus that is proper over `k`, is
the sum over the points `b` of `B` of the lengths of the local rings `𝒪_{B,b}`. -/
theorem curveAutomorphismGraphLocalTerm :
    CurveAutomorphismGraphLocalTermStatement.{u} :=
  curveAutomorphismGraphLocalTermPointReduction curveAutomorphismGraphPointLocalTerm

end Langlands.Henniart.Laumon
