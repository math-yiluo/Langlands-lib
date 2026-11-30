import Langlands.Shimura.PEL.HarrisTaylorCMEtaleSheafFromDescent
import Langlands.AbelianScheme.ConnectedGeometricPointHomFaithfulnessProof
import Langlands.AbelianScheme.ConnectedEtaleRationalHomDescentProof
import Langlands.AbelianScheme.PolarizedAbelianSchemeEtaleDescentProof
import Langlands.AlgebraicGeometry.Picard.DualAbelianBaseChangeProof

/-! # Étale descent of the original normalized Harris CM classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel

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

/-- The normalized Harris CM class presheaf at small levels satisfies
étale descent. -/
theorem cmSmallLevelEtaleSheaf :
    CMSmallLevelEtaleSheafStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor :=
  let P : Prerequisites.{0} :=
    ⟨preservation, square, universality, stability, composition, unitCoherence,
      associativity, comparison, symmetry, dualAbelianBaseChange, polarizationStability⟩
  cmSmallLevelEtaleSheaf_of_descent D C P compatibility h htor
    dualityNaturality polarizationStability connectedGeometricPointHomFaithfulness
    connectedEtaleRationalHomDescent polarizedAbelianSchemeEtaleDescent

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
