import Langlands.Representation.RealReductive.PrimaryFromCartanData
import Langlands.Representation.RealReductive.ConnectedLimitPrimaryReduction
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesLowestKTypeReductionProof
import Langlands.Representation.RealReductive.IntegralBlattnerConstructionReductionProof
import Langlands.Representation.RealReductive.CompactCartanFundamentalSeriesProof
import Langlands.Representation.RealReductive.UnitaryCoinvariantBoundProof
import Langlands.Representation.RealReductive.JacquetWeightTranslationProof
import Langlands.Representation.RealReductive.CompactCartanIntegralCoverProof
import Langlands.Representation.RealReductive.BlattnerBottomWeightProof
import Langlands.Representation.RealReductive.BlattnerModelDescentProof
import Langlands.Representation.RealReductive.CoefficientAsymptoticsProof
import Langlands.Representation.RealReductive.StrictCoinvariantSquareIntegrabilityReduction
import Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterReductionProof
import Langlands.Representation.RealReductive.CompactCartanFormulaOrbitProof
import Langlands.Representation.RealReductive.BlattnerCartanTraceProof
import Langlands.Representation.RealReductive.DiscreteEllipticOrthogonalityProof
import Langlands.Representation.RealReductive.ConnectedLimitInductionReductionStatement

/-! # Irreducibility of connected nondegenerate limits of discrete series -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Archimedean
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}
namespace RealReductiveGroup

variable [ConnectedSpace G] {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {lam : 𝔱 →ₗ[ℝ] ℂ}

local notation "HC" => GKModule.ofHilbertRepresentation R
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem irreducible_of_nondegenerate_limit {δ : HilbertRepresentation.{v, w} G}
    (hlim : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ) (hnd : R.IsNondegenerateParameter 𝔱 lam Δ) :
    ((HC) δ).IsIrreducible := by
  refine R.isIrreducible_limit_of_regularSeed_primaryRoundTrips hlim hnd ?_ ?_
  · intro h𝔱 hΔ ζ s hs m π hπ hpos
    have heq : s = borel R.zeroGroup := hs.measurable_eq
    subst s
    obtain ⟨X, hx, he⟩ := exists_equivalent_blattnerModel_ofParameter
      (integralBlattnerConstructionReduction compactCartanFundamentalSeries
        unitaryCoinvariantBound jacquetWeightTranslation)
      (compactCartanIntegralCover R) (blattnerModelDescent R)
      (strictCoinvariantSquareIntegrability_of_asymptotics coefficientAsymptotics R)
      (blattnerCartanTrace R) (compactCartanFormulaOrbit R) (discreteEllipticOrthogonality R)
      (discreteSeriesRegularCharacterReduction A G R harishChandraRegularCharacter) inferInstance hπ
      (isHarishChandraModuleOf_harishChandra R π.toFrechet)
    exact (isFullSliceRegularSeed_of_equivalent_blattnerModel (blattnerBottomWeight R)
      (μ := m) h𝔱 hΔ hpos hπ hx he).2
  · intro h𝔱 hΔ μ _ _ m π F hfin hdom hint _ _ hπ hψ hF f hf hw hk
    let : FiniteDimensional ℂ F.Space := hfin
    have h₀ := R.zeroGroup_eq_top_of_isCompactCartan h𝔱
    have hunit : π.IsUnitary := fun g => hπ.2.2.2.2.2.1.1 ⟨g, h₀.ge trivial⟩
    let : m.IsHaarMeasure := hπ.2.2.2.1
    have hdata := hasUniformCartanRoundTripData_of_regular_shift h𝔱 hΔ hdom hint hπ.2.2.1 hF hf hw hk
    have h := hdata.hasPrimaryHilbertRoundTrips h₀ (R.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱) m
    exact h.hasPrimaryRoundTrips R.isInnerType_of_connectedSpace hunit hπ.2.2.2.2.1 (R.isEquivalent_finiteDual F)

end RealReductiveGroup

open scoped Langlands.RealReductive in
theorem connectedNondegenerateLimitIrreducible_via_coefficientAsymptotics :
    ConnectedNondegenerateLimitIrreducibleStatement.{u,v,w} := by
  intro A _ _ _ _ _ G _ _ _ _ R 𝔱 lam Δ δ hlim hnd
  exact RealReductiveGroup.irreducible_of_nondegenerate_limit hlim hnd

end Langlands.RealReductive
