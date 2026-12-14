import Langlands.Representation.RealReductive.CompactCartanFundamentalSeriesProof
import Langlands.Representation.RealReductive.ConnectedLimitPrimaryReduction
import Langlands.Representation.RealReductive.PrimaryFromCartanData
import Langlands.Representation.RealReductive.FiniteHilbertDual
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesLowestKTypeReductionProof
import Langlands.Representation.RealReductive.BlattnerBottomWeightProof
import Langlands.Representation.RealReductive.BlattnerCartanTraceProof
import Langlands.Representation.RealReductive.BlattnerModelDescentProof
import Langlands.Representation.RealReductive.CompactCartanIntegralCoverProof
import Langlands.Representation.RealReductive.CompactCartanFormulaOrbitProof
import Langlands.Representation.RealReductive.DiscreteEllipticOrthogonalityProof
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterProof
import Langlands.Representation.RealReductive.IntegralBlattnerConstructionReductionProof
import Langlands.Representation.RealReductive.JacquetWeightTranslationProof
import Langlands.Representation.RealReductive.StrictCoinvariantSquareIntegrabilityProof
import Langlands.Representation.RealReductive.UnitaryCoinvariantBoundProof
import Langlands.Representation.RealReductive.ConnectedLimitInductionReductionStatement

set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup
universe u v w

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Harish-Chandra module of a nondegenerate limit on a connected group is simple. -/
theorem connectedNondegenerateLimitIrreducible :
    ConnectedNondegenerateLimitIrreducibleStatement.{u,v,w} := by
  intro A _ _ _ _ _ G _ _ _ hG R t lam Δ δ hlim hnd
  refine R.isIrreducible_limit_of_regularSeed_primaryRoundTrips hlim hnd ?_ ?_
  · intro ht hΔ ζ ms hb m π hπ hp
    have heq : ms = borel R.zeroGroup := hb.measurable_eq
    subst ms
    obtain ⟨X, hx, he⟩ := exists_equivalent_blattnerModel_ofParameter
      (integralBlattnerConstructionReduction compactCartanFundamentalSeries unitaryCoinvariantBound jacquetWeightTranslation)
      (compactCartanIntegralCover R) (blattnerModelDescent R) (strictCoinvariantSquareIntegrability R)
      (blattnerCartanTrace R) (compactCartanFormulaOrbit R) (discreteEllipticOrthogonality R)
      (discreteSeriesRegularCharacter R) hG hπ (isHarishChandraModuleOf_harishChandra R π.toFrechet)
    exact (isFullSliceRegularSeed_of_equivalent_blattnerModel (blattnerBottomWeight R)
      ht hΔ hp hπ hx he).2
  · intro ht hΔ μ _ _ m π F hfin hd hint _ _ hπ _ hF f hf hw hk
    let : FiniteDimensional ℂ F.Space := hfin
    have h₀ := R.zeroGroup_eq_top_of_isCompactCartan ht
    have hu : π.IsUnitary := fun g => hπ.2.2.2.2.2.1.1 ⟨g, h₀.ge trivial⟩
    have hCartan := hasUniformCartanRoundTripData_of_regular_shift (F := F) ht hΔ hd hint
      hπ.2.2.1 hF hf hw hk
    let : m.IsHaarMeasure := hπ.2.2.2.1
    have hPrimary := hCartan.hasPrimaryHilbertRoundTrips h₀
      (R.lieSplitComponent_eq_bot_of_isCompactCartan ht) m
    exact hPrimary.hasPrimaryRoundTrips R.isInnerType_of_connectedSpace hu hπ.2.2.2.2.1
      (R.isEquivalent_finiteDual F)

end Langlands.RealReductive
