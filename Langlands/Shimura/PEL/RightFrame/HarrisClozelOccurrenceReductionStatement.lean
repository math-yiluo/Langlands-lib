import Langlands.Shimura.PEL.RightFrame.HarrisClozelStableDescentStatement
import Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatumStatement
import Langlands.Global.Arithmetic.HarrisConjugateSquareIntegrablePairStatement

/-! # Reduction of Clozel's transfer with the middle-degree occurrence

The occurrence statement `ClozelMiddleDegreeOccurrenceStatement` follows from the global
Jacquet–Langlands transfer with supercuspidal components at the division places, the
stability of its output under the involution, the square-integrable conjugate pair and
the triviality on the split centre of a conjugate self-dual cuspidal class, two local
facts on the places above a split place, and stable descent with the occurrence
(`ClozelStableDescentOccurrenceStatement`). The implication is a statement, not proved
here. See `HarrisClozelOccurrenceReductionStatement.md`.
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

/-- **Reduction of the occurrence statement** (Clozel 1991, the proofs of Théorème 5.3
and Théorème 5.7, printed pp. 141–144), on the division datum `D` and the Harris charts
`C`: the global Jacquet–Langlands transfer with supercuspidal components at the two
division places (`HarrisClozelSupercuspidalGlobalJLStatement`), the involution stability
of its output (`HarrisClozelInvolutionStabilityStatement`), the square-integrable
conjugate pair (`ConjugateSelfDualSquareIntegrablePairStatement`) and the triviality on
the split centre (`ConjugateSelfDualSplitCentreStatement`) of a conjugate self-dual
cuspidal class, the conjugate pair of places above a split place
(`SplitPlaceConjugatePairStatement`), the splitting of a quasi-split completion
(`QuasiSplitIsSplitAtStatement`) and stable descent with the middle-degree occurrence
(`ClozelStableDescentOccurrenceStatement`) imply `ClozelMiddleDegreeOccurrenceStatement`.
The statement is not proved here. -/
def ClozelMiddleDegreeOccurrenceReductionStatement : Prop :=
  Langlands.Shimura.HarrisClozel.HarrisClozelSupercuspidalGlobalJLStatement →
  Langlands.Shimura.HarrisClozel.HarrisClozelInvolutionStabilityStatement →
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
