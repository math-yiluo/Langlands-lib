import Langlands.Shimura.PEL.HarrisComplexUniformization
import Langlands.Shimura.PEL.HarrisRealHodgeComparison
import Langlands.Shimura.PEL.HarrisFormArithmetic
import Langlands.AbelianScheme.ComplexExponentialProof
import Langlands.AbelianScheme.ComplexPolarizationRiemannProof
import Langlands.AbelianScheme.ComplexRiemannProof

/-! # Complex uniformization of the Harris CM tower -/

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme Global
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry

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
  [Module.Finite ℚ A]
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
  (h : RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)

/-- The complex points of the Harris tower admit the level-compatible
uniformization defined by their periods. -/
theorem cmHarrisComplexUniformization :
    CMHarrisComplexUniformizationStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q :=
  cmHarrisComplexUniformization_of_inputs D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h
    (Classical.choice complexExponentialStatement) complexPolarizationRiemann
    (harrisRealHodgeComparison D C) complexRiemann (harrisFormArithmetic D)
    dualityNaturality polarizationStability htor q

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
