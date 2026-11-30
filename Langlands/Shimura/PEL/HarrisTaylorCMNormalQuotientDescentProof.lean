import Langlands.AlgebraicGeometry.FiniteFreeQuasiProjectiveQuotientProof
import Langlands.Shimura.PEL.HarrisTaylorCMEtaleSheafProof
import Langlands.Shimura.PEL.HarrisTaylorCMNormalQuotientConnectedFibre
import Langlands.Shimura.PEL.HarrisTaylorCMNormalQuotientReduction
import Langlands.Shimura.PEL.HarrisTaylorCMSublevelEtaleLiftProof

/-! # Normal-quotient descent of quasi-projective CM representability

The theorem `cmQuasiProjectiveNormalQuotient` proves
`CMQuasiProjectiveNormalQuotientStatement`: quasi-projective representability of
the normalized Harris CM class presheaf at a small normal sublevel `U'` of a
small level `U` descends to `U`. It applies the reduction
`cmQuasiProjectiveNormalQuotientStatement_of_premises` to its four premises,
proved by `finiteFreeQuasiProjectiveQuotient` (quasi-projective quotients by
free finite group actions), `cmSmallLevelEtaleSheaf` (étale descent of the
class presheaf), `cmSublevelEtaleLift` (étale-local lifting of classes to the
sublevel) and `cmNormalSublevelConnectedFibre` (transitivity in the fibres of
the forgetting transition on connected admissible tests: two classes at level
`U'` on such a test with the same image at level `U` differ by the inverse
right translation of an element of `U`).
-/

open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

/-- Quasi-projective representability of the normalized Harris CM class
presheaf descends from a small normal sublevel to the ambient small level. -/
theorem cmQuasiProjectiveNormalQuotient :
    CMQuasiProjectiveNormalQuotientStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor :=
  cmQuasiProjectiveNormalQuotientStatement_of_premises D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor
    Langlands.AlgebraicGeometry.finiteFreeQuasiProjectiveQuotient
    (cmSmallLevelEtaleSheaf D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor)
    (cmSublevelEtaleLift D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor)
    (cmNormalSublevelConnectedFibre D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
