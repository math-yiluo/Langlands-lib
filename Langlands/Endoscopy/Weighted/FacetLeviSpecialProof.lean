import Langlands.Endoscopy.Weighted.FacetLeviSpecial
import Langlands.Endoscopy.Weighted.FacetApartmentLift
import Langlands.Endoscopy.Weighted.FacetLeviSpecialReflection
import Langlands.Endoscopy.Weighted.FacetRootReflectionProof

/-! # Speciality of a rational Levi from root reflections of the ambient chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 120000

/-- Root reflections of the ambient chart at a special base make the position
special for every rational Levi chart restricting it. -/
theorem leviSpecial_of_rootReflection (hR : RootReflectionStatement.{i,x,y,r,u}) :
    LeviSpecialStatement.{i,x,y,r,u} := by
  intro D I R T k _ _ F _ _ _ _ A B P W t v₀ N hp hr hv C L s l hc hw hs hq hb
  obtain ⟨G₀⟩ := hb
  obtain ⟨S, _, a, hmax, hsub, -⟩ := G₀.special
  obtain ⟨a', ha, hmax', hsub'⟩ := hs.exists_torusLift hmax hsub
  have _ : Mono a.hom.hom.left := hmax.isSplitSubtorus.mono
  have _ : IsAffineHom C.G.X.hom := C.redG.isAffineHom
  exact hs.special_of_rootReflections hq ha hmax' hsub' (hR hp hr hv hc hw ⟨G₀⟩ hmax hsub)

/-- A special base position remains special in a rational Levi chart
restricting the ambient chart. -/
theorem leviSpecialStatement : LeviSpecialStatement.{i,x,y,r,u} :=
  leviSpecial_of_rootReflection rootReflection

end Langlands.Endoscopy.Weighted.Facet
