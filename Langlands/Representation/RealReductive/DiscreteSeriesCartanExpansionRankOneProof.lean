import Langlands.Representation.RealReductive.DiscreteSeriesCartanMomentRecognition
import Langlands.Representation.RealReductive.CompactCentreDerivedProductProof
import Langlands.Representation.RealReductive.BlattnerModelRealization
import Langlands.Representation.RealReductive.FullSliceFundamentalSeries
import Langlands.Representation.RealReductive.CompactCartanFundamentalSeriesProof
import Langlands.Representation.RealReductive.StrictCoinvariantSquareIntegrabilityProof
import Langlands.Representation.RealReductive.BlattnerCartanTraceProof
import Langlands.Representation.RealReductive.DiscreteEllipticOrthogonalityProof
import Langlands.Representation.RealReductive.CuspidalRegularMomentReductionProof
import Langlands.Representation.RealReductive.CuspidalIdentityLimit
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterProof
import Langlands.Representation.RealReductive.DiscreteCoefficientCuspidality

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem discreteSeriesCartanExpansionRankOne (R : RealReductiveGroup 𝔸 G) :
    DiscreteSeriesCartanExpansionRankOneStatement.{u, v, w} R := by
  intro _
  apply discreteSeriesCartanExpansion_of_cartanMoments R
    (fun hI => compactCentreDerivedProduct (R.zeroReductive hI).identityComponent)
  intro D _ _ _ S hc _ _ 𝔱 ht _ _ μ hμ
  have hmodels := RealReductiveGroup.hasBlattnerModels_of_fundamentalSeries.{u,v,w} ht
    compactCartanFundamentalSeries
  exact ⟨hmodels.realize ht hμ (strictCoinvariantSquareIntegrability S) (blattnerCartanTrace S)
    (discreteSeriesRegularCharacter S), discreteCoefficientCuspidality S,
    cuspidalRegularMomentReduction S (cuspidalIdentityLimit S), discreteEllipticOrthogonality S⟩

end Langlands.RealReductive
