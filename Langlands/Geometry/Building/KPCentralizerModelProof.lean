import Langlands.Geometry.Building.KPMoyPrasadModelStatements
import Langlands.Geometry.Building.KPMoyPrasadModelDescent
import Langlands.Geometry.Building.KPCentralizerLeviLift
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadApartmentIndependenceProof

/-! # Proof: the centralizer models `𝒵_r` over the integers of `F`

Let `Z = Z_G(S)` be the centralizer of the maximal split torus of building data `P`. This
module proves `CentralizerModelStatement` (KP 13.3.3; Kaletha–Prasad, *Bruhat–Tits theory: a new
approach* (2023)) and two identities over the integers of the maximal unramified extension `K`:

* `ApartmentLift.comap_centralizerBaseChange_minimalCongruentMoyPrasad`: for a special-torus
  apartment lift `L` of `P` and a point `y`, the preimage of `G(K)_{L.e y, r}` in `Z(K)` is the
  Moy–Prasad group `Z(K)_{x₀, r}` computed with the centralizer lift `L.centralizerLift` at the
  unique point `x₀` of the building of `Z` (KP Lemma 8.5.19 at constant depth);
* `ApartmentLift.comap_centralizerBaseChange_minimalCongruentMoyPrasad_eq`: the same preimage
  is `Z(K)_{x₀, r}` computed with the chosen lift `P.centralizerUnramifiedApartmentLift`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

private instance centralizerModelAffineHom {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

attribute [local instance] ParahoricBuildingData.centralizerAffineHom

namespace ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)

/-- **`Z(K) ∩ G(K)_{L.e y, r}` through the centralizer lift.** The preimage of
`G(K)_{L.e y, r}` in `Z(K)` is the Moy–Prasad group `Z(K)_{x₀, r}` of the centralizer lift
`L.centralizerLift` at the unique point `x₀` of the building of `Z`. -/
theorem comap_centralizerBaseChange_minimalCongruentMoyPrasad (y : P.Apartment) (r : ℝ≥0) :
    (L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e y) r).comap
        (rationalPoints.map
          ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map P.centralizer.j)) =
      L.centralizerLift.buildingData.minimalCongruentMoyPrasad
        L.centralizerLift.centralizer_isTorus (L.centralizerLift.e P.centralizerBuildingPoint) r := by
  have : Smooth (baseChanged F (UnramifiedClosure F) G).X.hom :=
    L.buildingData.isConnectedReductive.smooth
  have : ConnectedSpace (baseChanged F (UnramifiedClosure F) G).X.left :=
    L.buildingData.isConnectedReductive.connectedSpace
  have : Smooth (baseChanged F (UnramifiedClosure F) P.centralizer.Z).X.hom :=
    (centralizer_baseChange_isConnectedReductive P).smooth
  exact L.buildingData.comap_moyPrasadWith_eq_leviBuildingData_of_val
    (t.leviCocharacter P.genericCocharacter)
    ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map P.centralizer.j)
    (t.isRepresentedBy_dynamicCentralizer_leviCocharacter _ genericCocharacter_isGeneric)
    t.toCentralizer.upstairsInclusion t.toCentralizer_upstairsInclusion_comp
    (IsClosedSubgroup.baseChange (algebraBaseMap F (UnramifiedClosure F))
      P.centralizer.isClosedSubgroup)
    (centralizer_baseChange_isConnectedReductive P) t.toCentralizer.isMaximalSplitTorus
    (L.buildingData.minimalCongruentTorusFiltration L.centralizer_isTorus) (L.e y)
    (L.centralizerLift.e P.centralizerBuildingPoint) (L.centralizerLift_e_val y) r
    (L.buildingData.minimalCongruentMoyPrasad_leviIntersection L.centralizer_isTorus _ (L.e y) r)

/-- **`Z(K) ∩ G(K)_{L.e y, r} = Z(K)_{x₀, r}` for the chosen lift of `Z`.** The preimage of
`G(K)_{L.e y, r}` in `Z(K)` is the Moy–Prasad group of the chosen special-torus lift
`P.centralizerUnramifiedApartmentLift` of the building of `Z` at its unique point. -/
theorem comap_centralizerBaseChange_minimalCongruentMoyPrasad_eq (y : P.Apartment) (r : ℝ≥0) :
    (L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e y) r).comap
        (rationalPoints.map
          ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map P.centralizer.j)) =
      P.centralizerUnramifiedApartmentLift.2.buildingData.minimalCongruentMoyPrasad
        P.centralizerUnramifiedApartmentLift.2.centralizer_isTorus
        (P.centralizerUnramifiedApartmentLift.2.e P.centralizerBuildingPoint) r := by
  rw [L.comap_centralizerBaseChange_minimalCongruentMoyPrasad y r]
  exact minimalCongruentMoyPrasadApartmentIndependence F _ _ _ _ _ _ _
    (centralizerLift_isSameBuildingPoint L.centralizerLift P.centralizerUnramifiedApartmentLift.2) r

end ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

/-- **KP 13.3.3: the centralizer models `𝒵_r`.** The descent of the model of `Z_K` at the
point `x₀` of the building of `Z`, for the chosen lift; its `𝒪[F]`-points are `Z(F)_r` by
definition, and for every lift `L` of the building of `G` and every point `x` the image in
`G(K)` of its integral points over the integers of `K` is `j_K(Z(K)) ⊓ G(K)_{L.e x, r}`. -/
theorem centralizerModel : CentralizerModelStatement.{u} := by
  intro F _ _ _ _ G _ P r
  obtain ⟨M, hM, hconn, hpts⟩ :=
    P.centralizerUnramifiedApartmentLift.2.exists_minimalCongruentMoyPrasadModel
      P.centralizerBuildingPoint r
  refine ⟨M, hM, hconn, hpts, ?_, fun t L x => ?_⟩
  · rw [M.integralPoints_eq_comap_baseChangeUnramified, hpts]
    rfl
  · rw [hpts, ← L.comap_centralizerBaseChange_minimalCongruentMoyPrasad_eq x r,
      Subgroup.map_comap_eq]

end Langlands.Geometry.Building
