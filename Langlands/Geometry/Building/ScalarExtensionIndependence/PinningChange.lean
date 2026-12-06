import Langlands.Geometry.Building.ScalarExtensionIndependence.PinnedTorusChange

/-! # The quasi-split scalar extension for two pinnings over one splitting field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

attribute [local instance] Langlands.GroupScheme.GaloisPinningData.baseChangeIsAffineHom

section TorusChangeExtension

variable {k ℓ K : Type u} [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] [FiniteDimensional k K] [IsGalois k K]
  [FiniteDimensional ℓ K] [IsGalois ℓ K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
  (Q₁ : GaloisCompatiblePinningData k K G) (hj₁ : (torusCentralizer B.i).IsRepresentedBy Q₁.inclusion)
  (hjc₁ : IsClosedSubgroup Q₁.inclusion)
  (Q₂ : GaloisCompatiblePinningData k K G) (hj₂ : (torusCentralizer B.i).IsRepresentedBy Q₂.inclusion)
  (hjc₂ : IsClosedSubgroup Q₂.inclusion)
  (C₁ C₂ : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G))
  (a₁ : C₁.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj Q₁.torus).toGrp)
  (ha₁ : IsLargestSplitSubtorus a₁)
  (hCa₁ : a₁ ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map Q₁.inclusion = C₁.i)
  (a₂ : C₂.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj Q₂.torus).toGrp)
  (ha₂ : IsLargestSplitSubtorus a₂)
  (hCa₂ : a₂ ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map Q₂.inclusion = C₂.i)
  (e : C₁.S ≅ C₂.S)
  (h : C₁.i ≫ (Iso.refl (baseChanged k ℓ G)).hom = CommGroupScheme.groupHom e.hom ≫ C₂.i)

private instance torusChangeExtensionSmooth : Smooth (baseChanged k ℓ G).X.hom := by
  change Smooth (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance
private instance torusChangeExtensionFiniteType :
    LocallyOfFiniteType (baseChanged k ℓ G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance
private instance torusChangeExtensionMono (Q : GaloisCompatiblePinningData k K G) :
    Mono ((GroupScheme.baseChange (algebraBaseMap k K)).map Q.inclusion).hom.hom.left := by
  let : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap k K)).map
    Q.inclusion).hom.hom.left := Q.isMaximalTorus_baseChange.2.1
  infer_instance

set_option quotPrecheck false
local notation "hvℓ" => henselianExtensionValuation_surjective hv hH ℓ
local notation "hHℓ" => henselianExtensionValuation_henselian hv hH ℓ
local notation "θ₁" => quasiSplitFiniteSeparableExtension hv hH Q₁ B hj₁ hjc₁ C₁ a₁ ha₁ hCa₁
local notation "θ₂" => quasiSplitFiniteSeparableExtension hv hH Q₂ B hj₂ hjc₂ C₂ a₂ ha₂ hCa₂
local notation "E₁" => normalizedSplitChevalleyApartment hv hH Q₁
local notation "E₂" => normalizedSplitChevalleyApartment hv hH Q₂
local notation "tr₁" => KPApartmentData.reducedBuildingTransportEquiv (torusTowerIso k ℓ K Q₁.torus)
  (towerBaseChangeIso k ℓ K G).symm (towerBaseChangeIso_square k ℓ K Q₁.inclusion) (E₁)
local notation "tr₂" => KPApartmentData.reducedBuildingTransportEquiv (torusTowerIso k ℓ K Q₂.torus)
  (towerBaseChangeIso k ℓ K G).symm (towerBaseChangeIso_square k ℓ K Q₂.inclusion) (E₂)
local notation "ate₁" => KPApartmentData.apartmentTransportEquiv (torusTowerIso k ℓ K Q₁.torus)
  (towerBaseChangeIso k ℓ K G).symm (towerBaseChangeIso_square k ℓ K Q₁.inclusion) (E₁)
local notation "ate₂" => KPApartmentData.apartmentTransportEquiv (torusTowerIso k ℓ K Q₂.torus)
  (towerBaseChangeIso k ℓ K G).symm (towerBaseChangeIso_square k ℓ K Q₂.inclusion) (E₂)
local notation "A₂" => KPApartmentData.transport (torusTowerIso k ℓ K Q₂.torus)
  (towerBaseChangeIso k ℓ K G).symm (towerBaseChangeIso_square k ℓ K Q₂.inclusion) (E₂)
local notation "φ" => representedTorusIso hj₁ hj₂
local notation "φK" => (CommGroupScheme.baseChange (algebraBaseMap k K)).mapIso (φ)
local notation "sqK" => baseChange_transport_square K (φ) (representedTorusIso_comp hj₁ hj₂)
local notation "κ" => KPApartmentData.reducedBuildingTransportEquivOfMem (φK)
  (Iso.refl (baseChanged k K G)) (sqK) (E₁) (E₂) (normalizedSplitChevalleyOrigin hv hH Q₁)
  (normalizedSplitChevalleyApartment_transport_mem hv hH B Q₁ hj₁ Q₂ hj₂ _)
local notation "αK" => KPApartmentData.apartmentTransportAffineEquivOfMem (φK)
  (Iso.refl (baseChanged k K G)) (sqK) (E₁) (E₂) (normalizedSplitChevalleyOrigin hv hH Q₁)
  (normalizedSplitChevalleyApartment_transport_mem hv hH B Q₁ hj₁ Q₂ hj₂ _)
local notation "Φ" => IntegerValuationBuildingData.buildingComparison C₁ C₂ e
  (Iso.refl (baseChanged k ℓ G)) h

set_option maxHeartbeats 1600000 in
/-- **Changing the pinning over one splitting field.** For two Galois-compatible pinnings over
the same finite Galois splitting field `K ⊇ ℓ`, both representing the centralizer of the maximal
split torus, and two building data `C₁`, `C₂` for `G ×ₖ ℓ` with the same maximal split torus,
the comparison of `C₁` with `C₂` carries the quasi-split scalar extension built with the first
pinning to the one built with the second. -/
theorem quasiSplitFiniteSeparableExtension_torusChange (x : B.ReducedBuilding) :
    Φ ((θ₁).embedding x) = (θ₂).embedding x := by
  have := towerIteratedInclusion_mono (ℓ := ℓ) (K := K) Q₁ hjc₁
  have := towerIteratedInclusion_mono (ℓ := ℓ) (K := K) Q₂ hjc₂
  obtain ⟨H₁, β₁, h1eq, h1ch, h1fix, h1v, h1comp⟩ :=
    quasiSplitFiniteSeparableExtension_factorization' hv hH Q₁ B hj₁ hjc₁ C₁ a₁ ha₁ hCa₁
  obtain ⟨H₂, β₂, h2eq, h2ch, h2fix, h2v, h2comp⟩ :=
    quasiSplitFiniteSeparableExtension_factorization' hv hH Q₂ B hj₂ hjc₂ C₂ a₂ ha₂ hCa₂
  have hkF := reducedBuildingTransportEquivOfMem_pinnedGaloisBuildingExtension hv hH B Q₁ hj₁ hjc₁
    Q₂ hj₂ hjc₂
  have hC₁ : C₁.i = CommGroupScheme.groupHom e.hom ≫ C₂.i := by
    rw [← h, Iso.refl_hom, Category.comp_id]
  have hj₁ℓ := baseChange_represents hv hH Q₁ B hj₁ C₁ a₁ ha₁ hCa₁
  have hj₂ℓ := baseChange_represents hv hH Q₂ B hj₂ C₂ a₂ ha₂ hCa₂
  have hj' : (torusCentralizer C₁.i).IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map Q₂.inclusion) := by
    rw [hC₁, show CommGroupScheme.groupHom e.hom = (commGroupSchemeGroupIso e).hom from rfl,
      torusCentralizer_iso_comp]
    exact hj₂ℓ
  have hjct₂ : IsClosedSubgroup ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map Q₂.inclusion) :=
    hjc₂.baseChange (algebraBaseMap k ℓ)
  have : Mono ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map Q₂.inclusion).hom.hom.left := by
    let : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map
      Q₂.inclusion).hom.hom.left := hjct₂
    infer_instance
  have hse : e.hom ≫ (Additive.ofMul (torusCentralizerFactor C₂.i hj₂ℓ) :
        C₂.S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj Q₂.torus) =
      (Additive.ofMul (torusCentralizerFactor C₁.i hj') :
        C₁.S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj Q₂.torus) := by
    apply congrArg Additive.ofMul
    have key : (CommGroupScheme.groupHom e.hom ≫ torusCentralizerFactor C₂.i hj₂ℓ) ≫
          (GroupScheme.baseChange (algebraBaseMap k ℓ)).map Q₂.inclusion =
        torusCentralizerFactor C₁.i hj' ≫
          (GroupScheme.baseChange (algebraBaseMap k ℓ)).map Q₂.inclusion := by
      rw [Category.assoc, torusCentralizerFactor_comp, torusCentralizerFactor_comp, hC₁]
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    exact (cancel_mono ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map
      Q₂.inclusion).hom.hom.left).mp (congrArg (fun q => q.hom.hom.left) key)
  have hse1 : (Additive.ofMul (torusCentralizerFactor C₁.i hj₁ℓ) :
        C₁.S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj Q₁.torus) ≫
          (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).map (φ).hom =
      (Additive.ofMul (torusCentralizerFactor C₁.i hj') :
        C₁.S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj Q₂.torus) := by
    apply congrArg Additive.ofMul
    have key : (torusCentralizerFactor C₁.i hj₁ℓ ≫ CommGroupScheme.groupHom
          ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).map (φ).hom)) ≫
          (GroupScheme.baseChange (algebraBaseMap k ℓ)).map Q₂.inclusion =
        torusCentralizerFactor C₁.i hj' ≫
          (GroupScheme.baseChange (algebraBaseMap k ℓ)).map Q₂.inclusion := by
      rw [Category.assoc, baseChange_groupHom_comp ℓ (φ).hom (representedTorusIso_comp hj₁ hj₂),
        torusCentralizerFactor_comp, torusCentralizerFactor_comp]
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    exact (cancel_mono ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map
      Q₂.inclusion).hom.hom.left).mp (congrArg (fun q => q.hom.hom.left) key)
  have hfix2 : ∀ (y : C₁.Apartment) (σ : K ≃ₐ[ℓ] K),
      RootFunctionFamily.galoisAction ℓ K
          ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj Q₂.torus) (baseChanged k ℓ G) σ
          ((ate₂) (αK ((ate₁).symm (β₁ y)))).val =
        ((ate₂) (αK ((ate₁).symm (β₁ y)))).val := by
    intro y σ
    rw [KPApartmentData.apartmentTransportEquiv_val,
      RootFunctionFamily.galoisAction_tower_fixed_iff,
      KPApartmentData.apartmentTransportAffineEquivOfMem_val,
      RootFunctionFamily.galoisAction_transportEquiv_baseChange,
      KPApartmentData.apartmentTransportEquiv_symm_val,
      RootFunctionFamily.galoisAction_transportEquiv_symm_fixed k ℓ K Q₁.torus G σ _ (h1fix y σ)]
  have hkey : (fun y => H₂ (Φ y)) = fun y => (tr₂) (κ ((tr₁).symm (H₁ y))) := by
    refine eq_of_isGaloisScalarExtension_of_torus_eq hvℓ hHℓ (Q₂.baseChangeTower ℓ) C₁
      (GaloisCompatiblePinningData.baseChangeTower_torus ℓ Q₂)
      (GaloisCompatiblePinningData.baseChangeTower_inclusion_heq ℓ Q₂) hj' hjct₂
      (henselianExtensionValuation hv hH K) (henselianExtensionValuation_normalized_tower hv hH ℓ K)
      (A₂) _ _ ?inj1 ?gse1 ?inj2 ?gse2
    case inj1 =>
      exact fun y z hyz => (Φ).injective (H₂.injective hyz)
    case inj2 =>
      exact fun y z hyz => H₁.injective ((tr₁).symm.injective ((κ).injective
        ((tr₂).injective hyz)))
    case gse1 =>
      refine ⟨torusCentralizerFactor_comp C₁.i hj', fun g y => ?_,
        fun y => β₂ (IntegerValuationBuildingData.apartmentComparison C₁ C₂ e
          (Iso.refl (baseChanged k ℓ G)) h y),
        fun y => ?_, fun y w => ?_, fun y σ => h2fix _ σ⟩
      · rw [IntegerValuationBuildingData.buildingComparison_smul, Iso.refl_hom,
          rationalPoints_map_id, h2eq]
      · try dsimp only
        rw [IntegerValuationBuildingData.buildingComparison_apartmentMap, h2ch]
      · try dsimp only
        rw [IntegerValuationBuildingData.apartmentComparison_mk_vadd, h2v,
          scalarExtensionDirection_cocharacterRealCongr]
        erw [hse]
    case gse2 =>
      refine ⟨torusCentralizerFactor_comp C₁.i hj', fun g y => ?_,
        fun y => (ate₂) (αK ((ate₁).symm (β₁ y))), fun y => ?_, fun y w => ?_, hfix2⟩
      · have s1 : (tr₁).symm (H₁ (g • y)) =
            fieldEmbeddingSectionHom k ℓ K G g • (tr₁).symm (H₁ y) := by
          rw [h1eq, KPApartmentData.reducedBuildingTransportEquiv_symm_smul, Iso.symm_inv,
            rationalPoints_map_towerBaseChangeIso_rationalExtend]
        have s2 : ∀ z, κ (fieldEmbeddingSectionHom k ℓ K G g • z) =
            fieldEmbeddingSectionHom k ℓ K G g • κ z := by
          intro z
          rw [KPApartmentData.reducedBuildingTransportEquivOfMem_smul, Iso.refl_hom,
            rationalPoints_map_id]
        have s3 : ∀ z, (tr₂) (fieldEmbeddingSectionHom k ℓ K G g • z) =
            rationalExtend ℓ K (baseChanged k ℓ G) g • (tr₂) z := by
          intro z
          rw [KPApartmentData.reducedBuildingTransportEquiv_smul, Iso.symm_hom,
            ← rationalPoints_map_towerBaseChangeIso_rationalExtend k ℓ K G g,
            rationalPoints_map_inv_map_hom]
        rw [s1, s2, s3]
      · try dsimp only
        rw [h1ch, KPApartmentData.reducedBuildingTransportEquiv_symm_apartmentMap,
          KPApartmentData.reducedBuildingTransportEquivOfMem_apartmentMap,
          KPApartmentData.reducedBuildingTransportEquiv_apartmentMap]
      · try dsimp only
        rw [h1v, KPApartmentData.apartmentTransportEquiv_symm_vadd,
          KPApartmentData.apartmentTransportAffineEquivOfMem_mk_vadd,
          KPApartmentData.apartmentTransportEquiv_mk_vadd,
          torusTowerIso_baseChange_scalarExtensionDirection]
        erw [hse1]
  apply H₂.injective
  have hx : H₂ (Φ ((θ₁).embedding x)) = (tr₂) (κ ((tr₁).symm (H₁ ((θ₁).embedding x)))) :=
    congrFun hkey _
  rw [hx, h1comp x, Equiv.symm_apply_apply, hkF x, h2comp x]

end TorusChangeExtension

end Langlands.Geometry.Building
