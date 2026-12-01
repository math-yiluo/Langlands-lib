import Langlands.Geometry.Building.KPCentralizerLeviLift
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedProof

/-! # `Z(F)_r` and the standard Moy–Prasad groups of the ambient group (KP §9.8, B.10.13)

If the centralizer torus of some special-torus lift of the building of `Z` is weakly induced,
then `Z(F)_r = j⁻¹(G(F) ∩ G(K)_{x,r})` for every special-torus lift of the building of `G`,
every point `x` and every `r`, where `G(K)_{x,r}` are the standard Moy–Prasad groups.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G}

local notation "PZ" => P.centralizerParahoricBuilding

attribute [local instance] centralizerAffineHom

/-- Weak inducedness of the centralizer torus of a special-torus lift of the building of `Z`
does not depend on the lift: the tori of two lifts are conjugate under `Z(K)`, and the
conjugation identifies their centralizers. -/
theorem centralizerLift_isWeaklyInducedTorus {t t' : (PZ).UnramifiedComparisonTorus}
    (L : t.ApartmentLift) (L' : t'.ApartmentLift)
    (hW : IsWeaklyInducedTorus F (L.buildingData.centralizerTorus L.centralizer_isTorus)) :
    IsWeaklyInducedTorus F (L'.buildingData.centralizerTorus L'.centralizer_isTorus) := by
  obtain ⟨g, e₀, he₀⟩ := (maximalSplitTorusConjugacy (UnramifiedClosure F) _
    L.buildingData.isConnectedReductive).1 t.upstairsTorus t'.upstairsTorus
    t.upstairsInclusion t'.upstairsInclusion t.isMaximalSplitTorus t'.isMaximalSplitTorus
  let e := CommGroupScheme.isoOfGroupIso e₀
  have he : L.buildingData.i ≫ (GroupScheme.innerIso _ g).hom =
      CommGroupScheme.groupHom e.hom ≫ L'.buildingData.i := he₀
  exact IsWeaklyInducedTorus.of_iso F
    (T := L'.buildingData.centralizerTorus L'.centralizer_isTorus)
    (U := L.buildingData.centralizerTorus L.centralizer_isTorus)
    (MaximalUnramified.BuildingData.centralizerComparisonIso L.buildingData L'.buildingData e
      (GroupScheme.innerIso _ g) he).symm hW

end ParahoricBuildingData

/-- **Standard centralizer comparison** (KP §9.8 and Corollary B.10.13): if the centralizer
torus of some special-torus lift of the building of `Z` is weakly induced, then for every
special-torus lift `LG` of the building of `G`, every point `x` and every `r`,
`Z(F)_r = j⁻¹(G(F) ∩ G(K)_{LG.e x, r})`. -/
theorem minimalCongruentStandardCentralizerComparison :
    MinimalCongruentStandardCentralizerComparisonStatement.{u} := by
  intro F _ _ _ _ G _ P _ t L hW tG LG x r
  set L'' := LG.centralizerLift
  have hW'' := ParahoricBuildingData.centralizerLift_isWeaklyInducedTorus L L'' hW
  have hfilt : L''.buildingData.minimalCongruentTorusFiltration L''.centralizer_isTorus r =
      L''.buildingData.centralizerTorusFiltration L''.centralizer_isTorus r :=
    minimalCongruentWeaklyInduced F (L''.buildingData.centralizerTorus L''.centralizer_isTorus)
      L''.centralizer_isTorus hW'' r
  have hMP : L''.buildingData.minimalCongruentMoyPrasad L''.centralizer_isTorus
        (L''.e P.centralizerBuildingPoint) r =
      L''.buildingData.moyPrasad L''.centralizer_isTorus (L''.e P.centralizerBuildingPoint) r := by
    change L''.buildingData.moyPrasadWith
        (L''.buildingData.minimalCongruentTorusFiltration L''.centralizer_isTorus) _ r =
      L''.buildingData.moyPrasadWith
        (L''.buildingData.centralizerTorusFiltration L''.centralizer_isTorus) _ r
    unfold MaximalUnramified.BuildingData.moyPrasadWith
    rw [hfilt]
  rw [LG.comap_centralizer_moyPrasad x r, ← hMP]
  exact (minimalCongruentCentralizerIndependence F G P tG.toCentralizer L'' r).symm

end Langlands.Geometry.Building
