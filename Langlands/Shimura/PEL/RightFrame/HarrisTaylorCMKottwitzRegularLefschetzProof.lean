import Langlands.Shimura.PEL.HarrisKottwitzRegularCentreProjection
import Langlands.Shimura.PEL.HarrisKottwitzRegularLefschetzCofinite
import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferGaloisReductionStatement
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularLefschetzReduction

/-! # The regular-support Lefschetz–automorphic trace identity -/

noncomputable section

universe wS wR

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality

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
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

/-- Kottwitz's regular-support trace identity at a fixed datum and level. -/
theorem cmHarrisKottwitzRegularSupportLefschetzAutomorphicTrace :
    CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  refine cmHarrisKottwitzRegularSupportLefschetzTraceReduction.{wS, wR} D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U
    (cmHarrisKottwitzRegularSupportLefschetzGeometricSide.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U) ?_
  intro complexAlgebra
  let : _root_.Algebra K ℂ := complexAlgebra
  exact KottwitzReal.regularCentreProjection D C ρ

/-- The regular-support trace identity for every datum and small level. -/
theorem cmHarrisKottwitzRegularSupportLefschetzAutomorphicTraceEveryDatum :
    CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceEveryDatumStatement.{wS, wR} :=
  @cmHarrisKottwitzRegularSupportLefschetzAutomorphicTrace.{wS, wR}

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
