import Langlands.Shimura.PEL.RightFrame.HarrisClozelStableDescentStatement
import Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatumStatement
import Langlands.Shimura.Unitary.HarrisClozelRestrictedInvolutionStabilityStatement
import Langlands.Global.Arithmetic.HarrisConjugateSquareIntegrablePairStatement

/-! # Reduction of Clozel's middle-degree occurrence using matching at every place

The global Jacquet–Langlands transfer gives a summand with the constituent data
required by restricted involution stability and by stable descent. See
`HarrisClozelOccurrenceRestrictedReductionStatement.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false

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
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

variable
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

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

/-- On the datum `D` and charts `C`, the two-place supercuspidal global transfer,
involution stability for a summand with complete constituent matching, the two
facts on conjugate self-dual cuspidal classes, the two local facts on the datum,
and stable descent with occurrence imply `ClozelMiddleDegreeOccurrenceStatement`. -/
def ClozelMiddleDegreeOccurrenceRestrictedReductionStatement : Prop :=
  Langlands.Shimura.HarrisClozel.HarrisClozelSupercuspidalGlobalJLStatement →
  Langlands.Shimura.HarrisClozel.HarrisClozelRestrictedInvolutionStabilityStatement →
  Langlands.Global.Harris.ConjugateSelfDualSquareIntegrablePairStatement.{0, 0} →
  Langlands.Global.Harris.ConjugateSelfDualSplitCentreStatement.{0} →
  Langlands.Shimura.FiniteUnitary.SplitPlaceConjugatePairStatement.{0, 0} →
  Langlands.Shimura.FiniteUnitary.QuasiSplitIsSplitAtStatement.{0, 0, 0} →
  ClozelStableDescentOccurrenceStatement.{wS, wR} D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q existence geometry hRigid →
  ClozelMiddleDegreeOccurrenceStatement.{wS, wR} D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q existence geometry hRigid

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
