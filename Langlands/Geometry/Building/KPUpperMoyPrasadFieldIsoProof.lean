import Langlands.Geometry.Building.KPUpperMoyPrasadFieldIsoStatement
import Langlands.Geometry.Building.UnramifiedDepth.UpperDepth

/-! # Proof of the upper Moy–Prasad comparison under coefficient isomorphisms -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

universe u

namespace Langlands.Geometry.Building

/-- The point and Lie filtrations at corresponding points of the upper
buildings are identified by the same coefficient change. -/
theorem upperMoyPrasadFieldIso : UpperMoyPrasadFieldIsoStatement.{u} := by
  intro F l _ _ _ _ _ _ _ _ _ G _ H _ B C hT hU g hbij horder f he hval
  obtain ⟨c, s, a, E, hs, hE, hpoints⟩ :=
    B.exists_chartIso_of_fieldIso_with_depth C g hbij horder f he hval hT hU
  refine ⟨c, s, a, E, hs, hE, fun x y hxy r => ?_⟩
  have hr := hpoints x y hxy r
  exact ⟨hr, B.map_baseChangeMap_mem_moyPrasadDepthLie_iff
    C g hbij f he hval hT hU x y r hr⟩

end Langlands.Geometry.Building
