import Langlands.Geometry.Building.KPMoyPrasadAdditiveRootComparison
import Langlands.Geometry.Building.KPMoyPrasadMatchedProduct
import Langlands.Geometry.Building.KPMoyPrasadUnitaryChart

/-! # Equivariance of the product comparison for matched tori -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 600000 in
/-- The specified unramified product comparison commutes with automorphisms
carrying the split torus of the source datum to that of the target datum. -/
theorem unramifiedMoyPrasadProductMatchedTorus :
    UnramifiedMoyPrasadProductMatchedTorusStatement.{u} := by
  intro F _ _ _ _ H _ B B' hT hT' hWeak hWeak' θ x x' hmatch hθ r s hr hrs hs φ φ' hφ hφ'
  obtain ⟨e, he⟩ := hmatch
  refine ⟨fun v _ => ⟨B.map_minimalCongruentMoyPrasad_of_mapsPoint B' hT hT' hθ v,
    B.map_moyPrasadDepthLie_of_mapsPoint B' hT hT' hθ v⟩, ?_⟩
  apply hφ.commutes_of_matchingTori_of_rootModels e he hθ hφ'
  intro a
  by_cases ha : 2 • a.1.val ∈ relativeRoots B.i
  · exact Or.inr ⟨ha, exists_moyPrasadUnitaryChart B a ha⟩
  · have hhigh : HasNoHigherRoots B.i a.1.val := by
      intro n hn
      rcases eq_or_lt_of_le hn with rfl | hn
      · exact ha
      · exact HasRelativeRootSystem.nsmul_not_mem_of_three_le
          (relativeRootSystem _ H B.isConnectedReductive B.S B.i B.isMaximalSplitTorus) a.1.2 hn
    let : Smooth H.X.hom := B.isConnectedReductive.smooth
    obtain ⟨U, j, hj, hjc, _, _⟩ := subgroup_has_smooth_closed_representative
      B.isMaximalSplitTorus.1.1 B.i a.1.val (mem_relativeRoots.mp a.1.2).1
    let : IsAffineHom U.X.hom := hjc.isAffineHom
    exact Or.inl ⟨U, inferInstance, j, hj,
      B.exists_congruenceData_of_nonmultipliable x a ha hhigh r s hj⟩

end Langlands.Geometry.Building
