import Langlands.Endoscopy.Weighted.FacetLeviInclusion
import Langlands.Endoscopy.Weighted.FacetSubsystemBoundsProof

/-! # Inclusion of full fixers for a rational Levi subgroup -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- A point fixing a position in the Levi chart fixes it in the ambient chart. -/
theorem leviInclusion : LeviInclusionStatement.{i,x,y,r,u} := by
  intro D I R T k _ _ F _ _ _ _ A B P W t v N hp hr hv C L s l hc hw hs _ g hg
  exact Chart.fixes_map_of_bounds (C := C) (l := l) hg
    (subsystemBounds hp hr W t hw hc s l hs v v hv hv g (Chart.carries_self_iff.mpr hg))

end Langlands.Endoscopy.Weighted.Facet
