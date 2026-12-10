import Langlands.Covering.KazhdanPatterson.KPBorelCuspidalSupportStepReduction
import Langlands.Covering.KazhdanPatterson.KPConstantTermTestCuspidal
import Langlands.Covering.KazhdanPatterson.KPConstantTermTestDecay
import Langlands.Covering.KazhdanPatterson.KPConstantTermTestUnfoldingProof

/-!
# Detection by the Borel constant term and the cuspidal components

A smooth metaplectic form on a Kazhdan–Patterson cover whose Borel constant term
vanishes and whose cuspidal components along every block shape vanish is zero.

The proof assembles three Library inputs about the constant-term test along a block
shape: it is a cuspidal test (`kpConstantTermTestCuspidal`), its pseudo-Eisenstein
majorant is rapidly decreasing on a fundamental domain (`kpConstantTermTestDecay`),
and its unfolding identifies the pairing with the constant term
(`kpConstantTermTestUnfolding`). `kpBlockConstantTermCuspidalStep_of_inputs` turns
them into the induction step, and `kpBorelCuspidalSupportDetection_of_step` runs the
downward induction over block shapes.
-/

namespace Langlands.KazhdanPatterson

universe u w

/-- A smooth metaplectic form on a Kazhdan–Patterson cover whose Borel constant term and
whose cuspidal components along all standard block parabolic subgroups other than the
Borel subgroup vanish is zero. -/
theorem kpBorelCuspidalSupportDetection : KPBorelCuspidalSupportDetectionStatement.{u, w} :=
  kpBorelCuspidalSupportDetection_of_step
    (kpBlockConstantTermCuspidalStep_of_inputs kpConstantTermTestCuspidal
      kpConstantTermTestDecay kpConstantTermTestUnfolding)

end Langlands.KazhdanPatterson
