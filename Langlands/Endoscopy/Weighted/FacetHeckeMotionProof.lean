import Langlands.Endoscopy.Weighted.FacetHeckeMotionStatement
import Langlands.Endoscopy.Weighted.FacetHeckeMotion
import Langlands.Endoscopy.Weighted.FacetHeckeWalls

/-! # Common motions split and lifts transport the wall arrangement -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-- Factorization at a base position and the action of lifts on the grades and alcoves. -/
theorem heckeMotion : HeckeMotionStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C t v₀ ht h₀ n
  refine ⟨ht.translation_mul_spherical h₀ n, ?_⟩
  intro f g hn
  exact ⟨fun _ hv => hn.sends ht f hv, fun _ hH => hn.isWall_image ht f hH,
    fun _ hv => hn.regular_iff ht f hv, fun _ _ hv hw => hn.sameAlcove_iff ht f hv hw⟩

end Langlands.Endoscopy.Weighted.Facet
