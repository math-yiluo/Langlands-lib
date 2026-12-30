import Langlands.Endoscopy.Weighted.NormalizedReflectionScaling
import Langlands.Endoscopy.Weighted.LeadingNormalizedSupport

/-! # The leading absolute statement for charts normalized by words -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000

/-- `LeadingAbsoluteStatement` for a chart normalized by words whose Weyl group has order
invertible in the residue field. -/
theorem leadingAbsolute_of_normalized : LeadingAbsoluteNormalizedStatement.{i,x,y,r,u} := by
  intro hLA D R k _ _ F _ _ _ _ A B P C U W hC hW Z₀ X₀ d Z hp v g
  dsimp only
  intro hg
  have hWK := isUnit_natCast_separableClosure A hW
  obtain ⟨m⟩ := PinnedOrbit.rootMaps hWK (c := fun _ => (1 : ℤ)) (fun _ => by simp)
  exact leadingAbsolute_of_reflectionScaling hLA C m
    (C.reflectionScaling_of_normalizedBy hC hW m) hW hp v g hg

end Langlands.Endoscopy.Weighted.Facet
