import Langlands.Shimura.PEL.HarrisKottwitzOnePlaceReduction
import Langlands.Representation.RealReductive.Bridge.HarrisOnePlaceFromParametrization
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationReductionProof
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Langlands.Representation.RealReductive.CompactCentreDerivedProductProof
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesParametrizationReductionProof
import Langlands.Representation.RealReductive.IntegralBlattnerConstructionReductionProof
import Langlands.Representation.RealReductive.CompactCartanFundamentalSeriesProof
import Langlands.Representation.RealReductive.UnitaryCoinvariantBoundProof
import Langlands.Representation.RealReductive.JacquetWeightTranslationProof
import Langlands.Representation.RealReductive.CompactCartanIntegralCoverProof
import Langlands.Representation.RealReductive.BlattnerModelDescentProof
import Langlands.Representation.RealReductive.StrictCoinvariantSquareIntegrabilityProof
import Langlands.Representation.RealReductive.BlattnerCartanTraceProof
import Langlands.Representation.RealReductive.CompactCartanFormulaOrbitProof
import Langlands.Representation.RealReductive.DiscreteCoefficientCuspidality
import Langlands.Representation.RealReductive.CuspidalRegularMomentReductionProof
import Langlands.Representation.RealReductive.CuspidalIdentityLimit
import Langlands.Representation.RealReductive.DiscreteEllipticOrthogonalityProof
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterProof

open Langlands.RealReductive
open NumberField Algebra Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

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
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- Under Harris's rank alternative, an exhaustive list of packet members without
repetition up to equivalence has length `n`. -/
theorem harrisDiscreteSeriesPacketCount [FiniteDimensional L W] :
    HarrisDiscreteSeriesPacketCountStatement.{u,v,w,a,h} D C ρ :=
  harrisOnePlacePacketCountReduction D C ρ <|
    harrisOnePlaceFromParametrization fun m _ =>
      discreteSeriesParametrizationReduction (clozelNoncompactUnitary m)
        (fun _ => compactCentreDerivedProduct _) (fun _ => compactCartanExponential _)
        (fun R => compactCartanExponential R) fun R =>
          semisimpleDiscreteSeriesParametrizationReduction R
            (integralBlattnerConstructionReduction compactCartanFundamentalSeries
              unitaryCoinvariantBound jacquetWeightTranslation)
            (compactCartanIntegralCover R)
            (blattnerModelDescent R) (strictCoinvariantSquareIntegrability R)
            (blattnerCartanTrace R) (compactCartanFormulaOrbit R)
            (discreteCoefficientCuspidality R)
            (cuspidalRegularMomentReduction R (cuspidalIdentityLimit R))
            (discreteEllipticOrthogonality R)
            (by
              intro meas borel
              exact discreteSeriesRegularCharacter R)

end Langlands.Shimura.KottwitzReal
