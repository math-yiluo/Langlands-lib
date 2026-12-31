import Langlands.Stabilization.Elliptic.GaloisTripleReduction
import Langlands.Stabilization.Elliptic.UntwistedOutFiniteProof
import Langlands.Stabilization.Coefficient.SemisimpleCentralizerProof
import Langlands.Stabilization.Elliptic.OuterActionLiftProof
import Langlands.Stabilization.Elliptic.QuasiSplitRealizationProof
import Langlands.Stabilization.Elliptic.DualIsomorphismRealizationProof
import Langlands.Stabilization.Elliptic.InnerRealizationDualProof

namespace Langlands.Stabilization.Elliptic

/-- Kottwitz's elliptic comparison for Galois extension data and quasi-split triples. -/
theorem galoisEllipticTriple : GaloisEllipticTripleStatement :=
  galoisEllipticTriple_of_structure UntwistedOutFiniteProof.untwistedOutFinite
    Coefficient.SemisimpleCentralizerProof.semisimpleCentralizer outerActionLift
    quasiSplitRealization dualIsomorphismRealization innerRealizationDual

end Langlands.Stabilization.Elliptic
