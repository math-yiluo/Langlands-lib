import Langlands.Global.AdelicIntertwiningAdjunctionReduction
import Langlands.Global.AdelicIntertwiningConvergentAdjunctionProof
import Langlands.Global.AdelicIntertwiningReflectedRegionProof
import Langlands.Global.AdelicIntertwiningContinuationProof
import Langlands.Global.AdelicIntertwiningCocycleProof
import Langlands.Global.AdelicIntertwiningImaginaryIsometryReduction

/-!
# Isometry of intertwining operators at imaginary points of holomorphy

The continued adjunction, the cocycle relation and meromorphic continuation give the
isometry in Mœglin–Waldspurger IV.3.12. The adjunction is obtained from the integral
adjunction and agreement of the continuation with the integral on the reflected regular region.
-/

namespace Langlands.Global

/-- **Adjunction of continued intertwining operators** (Mœglin–Waldspurger II.1.8 and
IV.1.9 (e)). -/
theorem intertwiningContinuedAdjunction : IntertwiningContinuedAdjunctionStatement :=
  intertwiningContinuedAdjunction_of_inputs intertwiningConvergentAdjunction
    intertwiningReflectedRegionAgreement.{0}

/-- **Isometry at imaginary points of holomorphy** (Mœglin–Waldspurger IV.3.12, first step).
The finite expansion at such a point preserves the induced inner products. -/
theorem intertwiningImaginaryIsometry : IntertwiningImaginaryIsometryStatement :=
  intertwiningImaginaryIsometry_of_inputs intertwiningContinuedAdjunction
    intertwiningCocycle.{0} intertwiningMeromorphicContinuation.{0}

end Langlands.Global
