import Langlands.Representation.RealReductive.Bridge.HarrisDiscreteSeriesLowestKTypeFromGeneral
import Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeReductionProof
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationReductionProof
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Langlands.Representation.RealReductive.CompactCartanFormulaOrbitProof
import Langlands.Representation.RealReductive.CompactCartanIntegralCoverProof
import Langlands.Representation.RealReductive.CompactCentreDerivedProductProof
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesParametrizationReductionProof
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesLowestKTypeReductionProof
import Langlands.Representation.RealReductive.BlattnerModelDescentProof
import Langlands.Representation.RealReductive.StrictCoinvariantSquareIntegrabilityProof
import Langlands.Representation.RealReductive.BlattnerBottomWeightProof
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterProof
import Langlands.Representation.RealReductive.DiscreteCoefficientCuspidality
import Langlands.Representation.RealReductive.BlattnerCartanTraceProof
import Langlands.Representation.RealReductive.CuspidalRegularMomentReductionProof
import Langlands.Representation.RealReductive.CuspidalIdentityLimit
import Langlands.Representation.RealReductive.DiscreteEllipticOrthogonalityProof
import Langlands.Representation.RealReductive.IntegralBlattnerConstructionReductionProof
import Langlands.Representation.RealReductive.CompactCartanFundamentalSeriesProof
import Langlands.Representation.RealReductive.UnitaryCoinvariantBoundProof
import Langlands.Representation.RealReductive.JacquetWeightTranslationProof

/-! # Lowest compact type of a Harris discrete-series summand -/

noncomputable section

open Algebra NumberField Module MeasureTheory
open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (coeff : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite (E →+* ℝ)

local notation "DerivedData" => RealReductiveGroup (Unit → Matrix (Fin n) (Fin n) ℂ)
  (commutator (clozelNoncompactUnitary n).zeroGroup)

/-- Each irreducible summand of a Harris packet member has a multiplicity-one
bottom compact highest weight and the positive-root bound on all compact highest weights. -/
theorem harrisDiscreteSeriesLowestKType [FiniteDimensional L W] :
    HarrisDiscreteSeriesLowestKTypeStatement.{u, v, w, a, h} D C coeff := by
  have hBuild := integralBlattnerConstructionReduction.{0, 0, h}
    compactCartanFundamentalSeries unitaryCoinvariantBound jacquetWeightTranslation
  have hParam (S : DerivedData) :=
    semisimpleDiscreteSeriesParametrizationReduction.{0, 0, h} S
      hBuild (compactCartanIntegralCover S) (blattnerModelDescent S)
      (strictCoinvariantSquareIntegrability S)
      (blattnerCartanTrace S) (compactCartanFormulaOrbit S) (discreteCoefficientCuspidality S)
      (cuspidalRegularMomentReduction S (cuspidalIdentityLimit S))
      (discreteEllipticOrthogonality S) (discreteSeriesRegularCharacter S)
  have hLowest (S : DerivedData) :=
    semisimpleDiscreteSeriesLowestKTypeReduction.{0, 0, h} S
      hBuild (compactCartanIntegralCover S) (blattnerModelDescent S)
      (strictCoinvariantSquareIntegrability S)
      (blattnerBottomWeight S) (blattnerCartanTrace S) (compactCartanFormulaOrbit S)
      (discreteEllipticOrthogonality S) (discreteSeriesRegularCharacter S)
  have hPar := discreteSeriesParametrizationReduction.{0, 0, h} (clozelNoncompactUnitary n)
    (fun _ => compactCentreDerivedProduct _) (fun _ => compactCartanExponential _)
    compactCartanExponential hParam
  have hLow := discreteSeriesLowestKTypeReduction.{0, 0, h} (clozelNoncompactUnitary n)
    hPar hLowest (fun _ => compactCentreDerivedProduct _)
  exact harrisDiscreteSeriesLowestKType_of_general D C coeff hLow hPar

end Langlands.RealReductive.Bridge
