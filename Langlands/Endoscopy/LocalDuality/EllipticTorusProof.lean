import Langlands.Endoscopy.LocalDuality.EllipticTorusReductionProof
import Langlands.Endoscopy.LocalDuality.ScTorusRootDatumProof
import Langlands.Endoscopy.LocalDuality.EllipticWeylTwistProof
import Langlands.Endoscopy.LocalDuality.WeylTwistRealizationReductionProof
import Langlands.Endoscopy.LocalDuality.NormalizerCocycleLiftProof
import Langlands.Endoscopy.LocalDuality.NormalizerCocycleRealizationReductionProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupPreimageCentralizerProof

/-! # Existence of elliptic maximal tori over nonarchimedean local fields

Every quasi-split group over a nonarchimedean local field has a `Choice` whose
simply connected inverse image torus has no nonzero Galois-fixed cocharacter.
The proof assembles the reductions and the proofs of their inputs in the Library.
-/

namespace Langlands.Endoscopy.LocalDuality

universe u

/-- Every quasi-split group over a nonarchimedean local field has an elliptic
maximal torus choice, in the sense of `LocalEllipticTorusStatement`. -/
theorem localEllipticTorus : LocalEllipticTorusStatement.{u} :=
  localEllipticTorusReduction scTorusRootDatum
    (weylTwistRealizationReduction NormalizerCocycleLift.normalizerCocycleLift
      (NormalizerCocycleRealizationReductionProof.normalizerCocycleRealizationReduction
        GroupScheme.AlgebraicFundamentalGroup.preimageTorusCentralizer))
    EllipticWeylTwistProof.ellipticWeylTwist

end Langlands.Endoscopy.LocalDuality
