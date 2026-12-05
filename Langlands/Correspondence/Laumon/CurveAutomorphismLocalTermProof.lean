import Langlands.Correspondence.Laumon.CurveAutomorphismLocalTermReduction
import Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTermProof

/-!
# The local terms of an automorphism of a curve are the fixed-point multiplicities

The local geometry of the fixed points
(`Langlands.Correspondence.Laumon.CurveAutomorphismLocalTermReduction`), together with the
local term formula on open and closed parts of the fixed scheme
(`Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTermProof`), gives
`CurveAutomorphismLocalTermStatement`.
-/

universe u

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

set_option synthInstance.maxHeartbeats 400000 in
/-- **The local terms of an automorphism of a curve are the fixed-point multiplicities**
(Raynaud 1965, §4, p. 136, the remark after formula (4); Serre, *Local Fields*, IV §1, p. 62).
For an automorphism `σ ≠ 1` of a proper smooth integral curve over an algebraically closed field
of characteristic `p ≠ ℓ`, the fixed points of positive multiplicity are finite in number and are
the points of the fixed locus, the multiplicity at a closed fixed point is `v_x(σ^♯ t - t)` for
a uniformizer `t`, and the local term of the trace class of the graph correspondence on an open
and closed part of the fixed locus is the sum of the multiplicities of its points. -/
theorem curveAutomorphismLocalTerm :
    CurveAutomorphismLocalTermStatement.{u} :=
  curveAutomorphismLocalTermReduction curveAutomorphismGraphLocalTerm

end Langlands.Henniart.Laumon
