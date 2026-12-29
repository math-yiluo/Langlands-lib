import Langlands.Endoscopy.Weighted.FacetInitialExpansionProof
import Langlands.Endoscopy.Weighted.FacetInitialTransportProof
import Langlands.Endoscopy.Weighted.FacetPinnedWeightProof

/-! # Initial Lie charts for matched pinned groups -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u v

/-- The expansions in common simple words realize one transport, whose weight
    action is given by the normalizer formula on each group. -/
theorem pinnedInitial : PinnedInitialStatement.{i,x,y,r,u,v} :=
  pinnedInitial_of_pieces pinnedExpansion pinnedTransport
    pinnedWeight.{i,x,y,r,u} pinnedWeight.{i,x,y,r,v}

end Langlands.Endoscopy.Weighted.Facet
