import Langlands.Geometry.Building.Admissible.CompositionProof
import Langlands.Geometry.Building.Admissible.LiftProduct
import Langlands.Geometry.Building.Admissible.ProductProjectionRigidity
import Langlands.Geometry.Building.Admissible.QuotientEnlarged
import Langlands.Geometry.Building.Admissible.QuotientStatement
import Langlands.Geometry.Building.GenericApartmentInjection
import Langlands.GroupScheme.Derived.IsomorphismFunctoriality
import Langlands.GroupScheme.Reductive.DirectProductProof
import Langlands.GroupScheme.SimplyConnected.CoverComparison

/-! # Admissible maps for quotient maps (KP Proposition 14.1.1) -/

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped Pointwise CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

open ValuationBuildingData

private theorem conjugate_map_smul_cover
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G H D P : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [IsAffineHom H.X.hom] {B : ValuationBuildingData G} {B' : ValuationBuildingData H}
    {d : D ⟶ G} {π : P ⟶ D} (hπ : IsSimplyConnectedDerivedCover d π)
    (f : G ⟶ H) {Φ : B.ReducedBuilding → B'.ReducedBuilding}
    (he : ∀ (x : rationalPoints P) (y : B.ReducedBuilding),
      Φ (rationalPoints.map (π ≫ d) x • y) =
        rationalPoints.map f (rationalPoints.map (π ≫ d) x) • Φ y)
    (g : rationalPoints G) (x : rationalPoints P) (y : B.ReducedBuilding) :
    (rationalPoints.map f g)⁻¹ • Φ (g • (rationalPoints.map (π ≫ d) x • y)) =
      rationalPoints.map f (rationalPoints.map (π ≫ d) x) •
        ((rationalPoints.map f g)⁻¹ • Φ (g • y)) := by
  let β := hπ.isDerivedSubgroup.mapIso hπ.isDerivedSubgroup (G.innerIso g)
  let α := hπ.isSimplyConnectedCover.isoOver hπ.isSimplyConnectedCover β
  have hα : α.hom ≫ π ≫ d = (π ≫ d) ≫ (G.innerIso g).hom := by
    rw [← Category.assoc α.hom, hπ.isSimplyConnectedCover.isoOver_hom_comp, Category.assoc,
      hπ.isDerivedSubgroup.mapIso_hom_comp, Category.assoc]
  let q := rationalPoints.map (π ≫ d)
  have hconj : q (rationalPoints.map α.hom x) = g * q x * g⁻¹ := by
    dsimp only [q]
    rw [← rationalPoints.map_comp_apply, hα, rationalPoints.map_comp_apply,
      rationalPoints_map_innerIso]
    rfl
  have hsrc : g * q x = q (rationalPoints.map α.hom x) * g := by
    rw [hconj, inv_mul_cancel_right]
  have htgt : (rationalPoints.map f g)⁻¹ * rationalPoints.map f (q (rationalPoints.map α.hom x)) =
      rationalPoints.map f (q x) * (rationalPoints.map f g)⁻¹ := by
    simp only [hconj, map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
  change (rationalPoints.map f g)⁻¹ • Φ (g • (q x • y)) = _
  rw [← mul_smul, hsrc, mul_smul, he, ← mul_smul, htgt, mul_smul]

/-- KP Proposition 14.1.1. A quotient satisfying the lift condition induces a unique
surjective admissible map of reduced buildings. On enlarged buildings the product with the
central factor map is admissible and every admissible map is its central translate. -/
theorem admissibleQuotient : AdmissibleQuotientStatement.{u} := by
  intro 𝔅 hvalid F _ _ _ _ G H _ _ hG hH f hf hlift B B'
  obtain ⟨I, D, C, J, L, q, j, dG, πG, dI, πI, l, hl, hfactors⟩ := hlift
  obtain ⟨N, e, hN, he⟩ := hl.exists_productProjection hfactors
  let hNred := hN.isConnectedReductive
  let hL := hl.cover_image.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  let hI := hl.cover_image.isConnectedReductive
  let hP := DirectProduct.isConnectedReductive_tensor hNred hL
  let : IsAffineHom N.X.hom := hNred.isAffineHom
  let : IsAffineHom L.X.hom := hL.isAffineHom
  let : IsAffineHom I.X.hom := hI.isAffineHom
  let : IsAffineHom (N ⊗ L).X.hom := hP.isAffineHom
  let : Smooth N.X.hom := hNred.smooth
  let : Smooth L.X.hom := hL.smooth
  let : Smooth (N ⊗ L).X.hom := hP.smooth
  let BN := 𝔅.buildingData F N hNred
  let BL := 𝔅.buildingData F L hL
  let P := 𝔅.buildingData F (N ⊗ L) hP
  let BP := withProductTorus P BN BL
  let πP := e.inv ≫ πG
  let qP := πP ≫ dG
  let cH := πI ≫ dI ≫ j
  have hπP : IsSimplyConnectedDerivedCover dG πP :=
    ⟨hG, hl.cover_source.isDerivedSubgroup, hl.cover_source.isSimplyConnectedCover.iso_comp e.symm⟩
  have hSquare : qP ≫ f = snd N L ≫ cH := by
    dsimp only [qP, πP, cH]
    rw [← hl.comp_eq]
    simp only [Category.assoc]
    rw [← reassoc_of% hl.lift_comp, ← he, Category.assoc, e.inv_hom_id_assoc]
  have hpoint (x : rationalPoints (N ⊗ L)) :
      rationalPoints.map f (rationalPoints.map qP x) =
        rationalPoints.map cH (rationalPoints.map (snd N L) x) := by
    rw [← rationalPoints.map_comp_apply, hSquare, rationalPoints.map_comp_apply]

  -- Identify the source with the product building and the target with its second factor.
  obtain ⟨A, hA⟩ := exists_isEquivariantBuildingIso_simplyConnectedCover dG πP hπP BP B
  obtain ⟨U, hU⟩ := (hvalid F I hI).existenceOfBuilding.simplyConnectedCovers J L hL dI πI
    hl.cover_image
  let : IsIso j := hl.isIso_imageInclusion hf hH
  obtain ⟨W, hW⟩ := (hvalid F I hI).existenceOfBuilding.centralQuotients H hH j
    (isCentralSurjection_of_isCentralIsogeny (isCentralIsogeny_of_isIso j))
  let E := U.trans W
  have hE : IsEquivariantBuildingIso BL B' (rationalPoints.map cH) E := by
    simpa only [cH, ← Category.assoc, ← map_comp_rationalPoints] using hU.trans hW
  have hGN : B.HasNormalizerApartmentStabilizer :=
    (hvalid F G hG).existenceOfBuilding.building.normalizerApartmentStabilizer
  have hHN : B'.HasNormalizerApartmentStabilizer :=
    (hvalid F H hH).existenceOfBuilding.building.normalizerApartmentStabilizer
  have hLN : BL.HasNormalizerApartmentStabilizer :=
    (hvalid F L hL).existenceOfBuilding.building.normalizerApartmentStabilizer
  have hGinj : Function.Injective B.apartmentMap :=
    B.apartment.apartmentMap_injective hG B.isMaximalSplitTorus
  have hHinj : Function.Injective B'.apartmentMap :=
    B'.apartment.apartmentMap_injective hH B'.isMaximalSplitTorus
  have hLinj : Function.Injective BL.apartmentMap :=
    BL.apartment.apartmentMap_injective hL BL.isMaximalSplitTorus
  have R : RelativeRootReflectionData BL.i := (𝔅.datum F L hL).rootDatum

  let projection := productProjection P BN BL
  let Φ : B.ReducedBuilding → B'.ReducedBuilding := E ∘ projection ∘ A.symm
  have hprojection (x : rationalPoints (N ⊗ L)) (y : BP.ReducedBuilding) :
      projection (x • y) = rationalPoints.map (snd N L) x • projection y :=
    productProjection_smul P BN BL x y
  have hΦcover (x : rationalPoints (N ⊗ L)) (y : B.ReducedBuilding) :
      Φ (rationalPoints.map qP x • y) = rationalPoints.map f (rationalPoints.map qP x) • Φ y := by
    change E (projection (A.symm (rationalPoints.map qP x • y))) = _
    rw [hA.symm_map_smul, hprojection, hE.2, hpoint]
    rfl
  have hTransport (Ψ : B.ReducedBuilding → B'.ReducedBuilding)
      (hΨ : ∀ (x : rationalPoints (N ⊗ L)) (y : B.ReducedBuilding),
        Ψ (rationalPoints.map qP x • y) = rationalPoints.map f (rationalPoints.map qP x) • Ψ y)
      (x : rationalPoints (N ⊗ L)) (y : BP.ReducedBuilding) :
      (E.symm ∘ Ψ ∘ A) (x • y) = rationalPoints.map (snd N L) x • (E.symm ∘ Ψ ∘ A) y := by
    simp only [Function.comp_apply, hA.2]
    change E.symm (Ψ (rationalPoints.map qP x • A y)) = _
    rw [hΨ, hpoint, hE.symm_map_smul]
  have hΦcharts : HasSurjectiveAffineCharts B B' Φ :=
    hE.1.hasSurjectiveAffineCharts.comp ((productProjection_hasSurjectiveAffineCharts P BN BL).comp
      (hA.1.hasSurjectiveAffineCharts_symm hGN))

  -- Conjugating the map by a rational point gives the same projection in the cover charts.
  have hΦequiv (g : rationalPoints G) (y : B.ReducedBuilding) :
      Φ (g • y) = rationalPoints.map f g • Φ y := by
    let Ψ : B.ReducedBuilding → B'.ReducedBuilding :=
      fun z => (rationalPoints.map f g)⁻¹ • Φ (g • z)
    have hΨcover : ∀ (x : rationalPoints (N ⊗ L)) (z : B.ReducedBuilding),
        Ψ (rationalPoints.map qP x • z) = rationalPoints.map f (rationalPoints.map qP x) • Ψ z :=
      conjugate_map_smul_cover hπP f hΦcover g
    have hcharts : HasSurjectiveAffineCharts BP BL (E.symm ∘ Ψ ∘ A) :=
      (hE.1.hasSurjectiveAffineCharts_symm hHN).comp
        ((hΦcharts.smul_comp_smul g (rationalPoints.map f g)⁻¹).comp hA.1.hasSurjectiveAffineCharts)
    obtain ⟨k, a, has, ha⟩ := hcharts 1
    simp only [translatedApartmentMap_one] at ha
    have heq : E.symm ∘ Ψ ∘ A = projection :=
      eq_productProjection_of_surjectiveChart P BN BL R hLinj hLN (hTransport Ψ hΨcover) a has ha
    have hy : (rationalPoints.map f g)⁻¹ • Φ (g • y) = Φ y := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, Ψ, Φ] using
        congrArg (fun z => E z) (congrFun heq (A.symm y))
    simpa only [smul_inv_smul] using
      congrArg (fun z : B'.ReducedBuilding => rationalPoints.map f g • z) hy
  have hΦ : IsAdmissibleMap B B' f Φ := by
    obtain ⟨h, a, has, ha⟩ := hΦcharts 1
    simp only [translatedApartmentMap_one] at ha
    obtain ⟨φ, hφ⟩ := exists_chartTorusMap_of_surjective hΦequiv hHN a has ha
    exact isAdmissibleMap_of_baseApartment hΦequiv hφ ha
      (affine_chart_map_vadd_of_equivariant hΦequiv hHinj hφ a ha)

  have hUniq (Ψ : B.ReducedBuilding → B'.ReducedBuilding) (hΨ : IsAdmissibleMap B B' f Ψ) :
      Ψ = Φ := by
    have hΨA : IsAdmissibleMap BP B' (qP ≫ f) (Ψ ∘ A) :=
      (hA.isAdmissibleMap hGN hGinj).comp hΨ
    obtain ⟨h, φ, hφ, a, ha⟩ := hΨA.exists_affineMap_and_torusMap 1
    simp only [IsChartTorusMap, innerIso_one_hom, Category.id_comp] at hφ
    let φprod : CommGroupScheme.prod BN.S BL.S ⟶ B'.S := φ
    have hφprod : productTorusInclusion BN.i BL.i ≫ snd N L ≫ cH =
        CommGroupScheme.groupHom φprod ≫ B'.i ≫ (H.innerIso h).hom := by
      rw [← hSquare]
      exact hφ
    let sInr := CommGroupScheme.groupHom (CommGroupScheme.prodInr BN.S BL.S)
    have htMap :
        BL.i ≫ cH = sInr ≫ CommGroupScheme.groupHom φprod ≫ B'.i ≫ (H.innerIso h).hom := by
      rw [← hφprod]
      rw [productTorusInclusion_snd_assoc, ← Category.assoc sInr]
      change BL.i ≫ cH = CommGroupScheme.groupHom
        (CommGroupScheme.prodInr BN.S BL.S ≫ CommGroupScheme.prodSnd BN.S BL.S) ≫ BL.i ≫ cH
      rw [CommGroupScheme.prodInr_snd]
      exact (Category.id_comp _).symm
    -- Pull back the whole target chart apartment. The second torus stabilizes it.
    have hstable (s : rationalPoints BL.S.toGrp) :
        rationalPoints.map cH (rationalPoints.map BL.i s) • (h • B'.apartmentImage) =
          h • B'.apartmentImage := by
      rw [← rationalPoints.map_comp_apply, htMap, rationalPoints.map_comp_apply,
        rationalPoints.map_comp_apply]
      exact torusPoint_smul_translatedApartment B' h _
    let Y := E.symm '' (h • B'.apartmentImage)
    have hImage : E '' Y = h • B'.apartmentImage := E.image_symm_image _
    have hY : BL.IsApartment Y := (hE.1.isApartment_image_iff _).1 (by rw [hImage]; exact ⟨h, rfl⟩)
    have hYeq : Y = BL.apartmentImage := hY.eq_apartmentImage_of_torus_stable hLN (fun s => by
      dsimp only [Y]
      rw [← image_smul_of_map_smul (B := B') (B' := BL)
        (hE.symm_map_smul (rationalPoints.map BL.i s)), hstable])
    have hImage' : E '' ((1 : rationalPoints L) • BL.apartmentImage) = h • B'.apartmentImage := by
      rw [one_smul, ← hYeq, hImage]
    obtain ⟨b, hb⟩ := hE.1.exists_affineEquiv_of_image hHN hImage'
    simp only [translatedApartmentMap_one, Function.comp_apply] at ha hb
    have heq : E.symm ∘ Ψ ∘ A = projection := eq_productProjection_of_baseChart P BN BL R hLinj
      (hTransport Ψ (fun x => hΨ.map_smul (rationalPoints.map qP x)))
      (b.symm.toAffineMap.comp a) (fun x => by
        apply E.injective
        change E (E.symm (Ψ (A (BP.apartmentMap x)))) = E (BL.apartmentMap (b.symm (a x)))
        rw [Equiv.apply_symm_apply, ha, hb, AffineEquiv.apply_symm_apply])
    funext y
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, Φ] using
      congrArg (fun z => E z) (congrFun heq (A.symm y))

  refine ⟨Φ, hΦ, hUniq, E.surjective.comp ((productProjection_surjective P BN BL).comp A.symm.surjective),
    hΦ.prod_centralFactorMap, fun Ψ hΨ => ?_⟩
  obtain ⟨ψ, w, hψ, hw⟩ := hΨ.exists_reduced_centralTranslate hf
  rw [hUniq ψ hψ] at hw
  exact ⟨w, hw⟩

end Langlands.Geometry.Building
