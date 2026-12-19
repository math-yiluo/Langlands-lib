import Langlands.Endoscopy.LocalDuality.CocenterClassesProof
import Langlands.Endoscopy.LocalDuality.CocenterH1Proof
import Langlands.Endoscopy.LocalDuality.CocenterInvariantProof
import Langlands.Endoscopy.LocalDuality.ComponentsProof
import Langlands.Endoscopy.LocalDuality.EllipticProjectionProof
import Langlands.Endoscopy.LocalDuality.EllipticTorusProof
import Langlands.Endoscopy.LocalDuality.FiniteRecoveryProof
import Langlands.Endoscopy.LocalDuality.ReductiveDualityReductionProof
import Langlands.Endoscopy.LocalDuality.ReductiveInvariantProof
import Langlands.Endoscopy.LocalDuality.RegularKernelProof
import Langlands.Endoscopy.LocalDuality.TorusDualityProof
import Langlands.Endoscopy.LocalDuality.TorusFundamentalProof
import Langlands.Endoscopy.LocalDuality.ZExtensionClassesProof
import Langlands.Endoscopy.LocalDuality.ZExtensionLiftProof
import Langlands.Endoscopy.LocalDuality.ZExtensionRefinementProof

/-! # Local duality for quasi-split groups via the algebraic fundamental group -/

namespace Langlands.Endoscopy.LocalDuality

universe u

/-- The z-extension invariant identifies local first cohomology naturally with the
torsion coinvariants of the algebraic fundamental group. Evaluation identifies
the components of the fixed dual centre with the characters of this cohomology. -/
theorem reductiveDuality : ReductiveDualityStatement.{u} := by
  have hinv : ReductiveInvariant.{u} :=
    reductiveInvariant torusDuality torusFundamental cocenterClasses localCocycleComparison
      cocenterH1 cocenterInvariant regularZExtension zExtensionLift zExtensionRefinement
      zExtensionClasses
  have hsurj : ReductiveSurjectivity.{u} :=
    (ellipticProjection torusFundamental).2 localEllipticTorus torusDuality hinv
  exact reductiveDualityReduction componentDuality torusDuality hinv hsurj

end Langlands.Endoscopy.LocalDuality
