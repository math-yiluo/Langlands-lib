import Langlands.Correspondence.Laumon.LocalFourierFiniteTargetPhaseReduction
import Langlands.Correspondence.Laumon.FourierFiniteCyclesProof
import Langlands.Correspondence.Laumon.FiniteTargetOriginMonodromyProof
import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroNaturalStalkProof
import Langlands.Correspondence.Laumon.CurvePerverseInfinityRepresentativeProof

/-!
# The phase at infinity of the transform at the origin, as a lisse lift

Proof of `LocalFourierFiniteTargetPhaseLiftStatement` (Laumon 1987, (2.3.2) and Proposition
(2.3.2.1) (iii), printed pp. 159–160, and Lemme (2.4.2.1) (ii), printed p. 162): the reduction
`localFourierFiniteTargetPhaseReduction` applied to the proofs of its four input statements.
-/

universe u v w

namespace Langlands.Henniart.Laumon

/-- **The phase at infinity of the transform at the origin, as a lisse lift** (Laumon 1987,
(2.3.2) and Proposition (2.3.2.1) (iii), printed pp. 159–160, and Lemme (2.4.2.1) (ii),
printed p. 162). -/
theorem localFourierFiniteTargetPhaseLift :
    LocalFourierFiniteTargetPhaseLiftStatement.{u, v, w} :=
  localFourierFiniteTargetPhaseReduction fourierFiniteVanishingCycles
    finiteTargetOriginMonodromy localFourierInfinityZeroNaturalStalk
    curvePerverseInfinityRepresentative

end Langlands.Henniart.Laumon
