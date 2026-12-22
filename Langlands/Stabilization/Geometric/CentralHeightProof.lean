import Langlands.Stabilization.Geometric.CentralHeight

/-! Functoriality of heights for a global central torus. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

open AdelicGroupPoints

namespace GlobalCentralTorus

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    (Z : GlobalCentralTorus G)

private theorem local_embed (i : G.Index) (v : Place F) (z : Z.LocalPoints v) :
    ((G.localization v).component i).toPlacePoints
        (rationalPoints.map ((Z.localTorus v).embed ((G.localization v).index i)) z) =
      affinePointsTarget Z.Z.toGrp (Z.embed i) (placeCompletion F v) (Z.toPlacePoints v z) := by
  have h : (Z.localTorus v).embed ((G.localization v).index i) ≫
      ((G.localization v).component i).iso.inv =
      (Z.identify v).inv ≫
        (GroupScheme.baseChange (GaloisPointComparison.baseMap F (AtPlace F v))).map
          (Z.embed i) := by
    apply (cancel_epi (Z.identify v).hom).mp
    rw [← Category.assoc, Z.localizes, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  have hz : rationalPoints.map ((G.localization v).component i).iso.inv
          (rationalPoints.map ((Z.localTorus v).embed ((G.localization v).index i)) z) =
      rationalPoints.map ((GroupScheme.baseChange
        (GaloisPointComparison.baseMap F (AtPlace F v))).map (Z.embed i))
        (rationalPoints.map (Z.identify v).inv z) := by
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, h]
  simp only [ComponentLocalization.toPlacePoints, toPlacePoints, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, hz, GaloisPointComparison.baseChangeCoeffEquiv_map]
  exact DFunLike.congr_fun (affinePointsTarget_naturality Z.Z.toGrp (Z.embed i)
    (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom)) _

private theorem height_at_place (i : G.Index) (v : Place F) (z : Z.LocalPoints v) :
    letI : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
    (G.localHeight i v (rationalPoints.map
      ((Z.localTorus v).embed ((G.localization v).index i)) z)).toAdd =
      realCharacterDualMap F Z.Z.toGrp (G.component i).G (Z.embed i)
        (characterLog F Z.Z.toGrp (ofPlace F Z.Z.toGrp v (Z.toPlacePoints v z))) := by
  let _ : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  let _ := (G.component i).reductive.isAffineHom
  let _ := isAffine_of_isAffineHom (G.component i).G.X.hom
  change characterLog F (G.component i).G (ofPlace F (G.component i).G v
    (((G.localization v).component i).toPlacePoints
      (rationalPoints.map ((Z.localTorus v).embed ((G.localization v).index i)) z))) = _
  rw [← characterLog_map, Z.local_embed]
  apply congrArg (characterLog F (G.component i).G)
  apply ext_atPlace
  intro w
  rw [atPlace_map]
  by_cases hw : w = v
  · subst w
    rw [atPlace_ofPlace_same, atPlace_ofPlace_same]
  · rw [atPlace_ofPlace_of_ne _ _ _ _ hw, atPlace_ofPlace_of_ne _ _ _ _ hw, map_one]

private theorem height_embed (V : Finset (Place F)) (i : G.Index) (z : Z.Points V) :
    (G.height V i (Z.embedAt V (G.indices V i) z)).toAdd =
      realCharacterDualMap F Z.Z.toGrp (G.component i).G (Z.embed i) (Z.torusHeight V z) := by
  change (∏ v : V, G.localHeight i v.val (Z.embedAt V (G.indices V i) z v)).toAdd = _
  rw [toAdd_prod, torusHeight, map_sum]
  exact Finset.sum_congr rfl fun v _ => Z.height_at_place i v.val (z v)

private theorem adelic_mem (i : G.Index) (z : AdelicGroupPoints F Z.Z.toGrp) :
    Z.embedAdeles i z ∈ Z.adelicDomain i := by
  exact ⟨characterLog F Z.Z.toGrp z,
    (characterLog_map F Z.Z.toGrp (G.component i).G (Z.embed i) z).symm⟩

private theorem finite_mem (V : Finset (Place F)) (j : G.Indices V) (z : Z.Points V) :
    Z.embedAt V j z ∈ Z.domain V j := by
  have key : ∀ (i : G.Index) (hi : G.indices V i = j),
      Z.embedAt V j z ∈ (hi ▸ Z.componentDomain V i : Subgroup (G.ComponentPoints V j)) := by
    rintro i rfl
    exact ⟨Z.torusHeight V z, (Z.height_embed V i z).symm⟩
  exact key _ (G.onto V j).choose_spec

end GlobalCentralTorus

theorem centralHeight : CentralHeightStatement.{u} :=
  fun Z => ⟨Z.local_embed, Z.height_embed, Z.adelic_mem, Z.finite_mem⟩

end Langlands.Stabilization.Geometric
