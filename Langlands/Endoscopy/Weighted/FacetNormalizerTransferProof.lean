import Langlands.Endoscopy.Weighted.FacetNormalizerMotion
import Langlands.Endoscopy.Weighted.FacetMotionAssembly

/-! # Transfer of normalizer realizations of cell targets -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u' w

/-- A normalizer realizing a cell target has a normalizer partner over the
second field realizing the same target with both prescribed grade maps. -/
theorem normalizerTransfer : NormalizerTransferStatement.{i,x,y,r,u,u',w} :=
  normalizerTransfer_of_pairedMotion normalizerPairedMotion

end Langlands.Endoscopy.Weighted.Facet
