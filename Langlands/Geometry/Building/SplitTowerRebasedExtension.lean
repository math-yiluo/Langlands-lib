import Langlands.Geometry.Building.SplitTowerExtensionComposition
import Langlands.Geometry.Building.TowerBaseChangeCoherence
import Langlands.Geometry.Building.ScalarExtensionIndependence.TransportCharts

/-! # Rebased comparison of a split scalar extension in a field tower -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

variable {k ℓ F E : Type u} [Field k] [Field ℓ] [Field F] [Field E]
  [Algebra k ℓ] [Algebra k F] [Algebra k E] [Algebra ℓ F] [Algebra ℓ E] [Algebra F E]
  [IsScalarTower k ℓ F] [IsScalarTower k ℓ E] [IsScalarTower k F E] [IsScalarTower ℓ F E]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {j : T.toGrp ⟶ G}
  {vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))}
  {vF : Valuation F (WithZero (Multiplicative ℤ))}
  {w : Valuation E (WithZero (Multiplicative ℤ))}

local notation "Tℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k ℓ)) T
local notation "T_F" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k F)) T
local notation "T_E" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k E)) T
local notation "TℓF" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap ℓ F)) Tℓ
local notation "TℓE" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap ℓ E)) Tℓ
local notation "Gℓ" => baseChanged k ℓ G
local notation "G_F" => baseChanged k F G
local notation "G_E" => baseChanged k E G
local notation "GℓF" => baseChanged ℓ F Gℓ
local notation "GℓE" => baseChanged ℓ E Gℓ
local notation "jℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k ℓ)) j
local notation "j_F" => (CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k F)) j :
  CommGroupScheme.toGrp T_F ⟶ G_F)
local notation "j_E" => (CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k E)) j :
  CommGroupScheme.toGrp T_E ⟶ G_E)
local notation "jℓF" => (CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap ℓ F)) jℓ :
  CommGroupScheme.toGrp TℓF ⟶ GℓF)
local notation "jℓE" => (CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap ℓ E)) jℓ :
  CommGroupScheme.toGrp TℓE ⟶ GℓE)
local notation "qF" => torusTowerIso k ℓ F T
local notation "qE" => torusTowerIso k ℓ E T
local notation "pF" => Iso.symm (towerBaseChangeIso k ℓ F G)
local notation "pE" => Iso.symm (towerBaseChangeIso k ℓ E G)
local notation "sqF" => towerBaseChangeIso_square k ℓ F j
local notation "sqE" => towerBaseChangeIso_square k ℓ E j
local notation "t" => torusTowerIso k F E T
local notation "tℓ" => torusTowerIso ℓ F E Tℓ
local notation "Restrict" => @RootFunctionFamily.towerFieldRestrict k F E _ _ _ _ _ _ _ T G

private instance affineℓ : IsAffineHom (Gℓ).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k ℓ))
  infer_instance
private instance affineF : IsAffineHom (G_F).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k F))
  infer_instance
private instance affineE : IsAffineHom (G_E).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k E))
  infer_instance
private instance affineℓF : IsAffineHom (GℓF).X.hom := by
  change IsAffineHom (Limits.pullback.snd (Gℓ).X.hom (algebraBaseMap ℓ F))
  infer_instance
private instance affineℓE : IsAffineHom (GℓE).X.hom := by
  change IsAffineHom (Limits.pullback.snd (Gℓ).X.hom (algebraBaseMap ℓ E))
  infer_instance

private theorem inverse_map_extend_of_eq {F E : Type u} [Field F] [Field E]
    {G₁ H₁ : GroupScheme (Spec (CommRingCat.of F))}
    {G₂ H₂ : GroupScheme (Spec (CommRingCat.of E))}
    (p₁ : G₁ ≅ H₁) (p₂ : G₂ ≅ H₂) (extend : rationalPoints H₁ → rationalPoints H₂)
    (x : rationalPoints G₁) (y : rationalPoints G₂) (x' : rationalPoints H₁) (y' : rationalPoints H₂)
    (hx : rationalPoints.map p₁.hom x = x') (hy : rationalPoints.map p₂.hom y = y')
    (h : extend x' = y') :
    rationalPoints.map p₂.symm.hom (extend (rationalPoints.map p₁.symm.inv x)) = y := by
  change rationalPoints.map p₂.inv (extend (rationalPoints.map p₁.hom x)) = y
  rw [hx, h, ← hy]
  simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id,
    Grp.id_hom_hom, Category.comp_id]

set_option maxHeartbeats 350000 in
omit [IsAffineHom G.X.hom] in
private theorem rebased_rationalExtend (g : rationalPoints Gℓ) :
    rationalPoints.map (pE).hom (fieldEmbeddingSectionHom k F E G
      (rationalPoints.map (pF).inv (rationalExtend ℓ F Gℓ g))) =
        rationalExtend ℓ E Gℓ g :=
  @inverse_map_extend_of_eq F E _ _ GℓF G_F GℓE G_E
    (towerBaseChangeIso k ℓ F G) (towerBaseChangeIso k ℓ E G)
    (fieldEmbeddingSectionHom k F E G) (rationalExtend ℓ F Gℓ g) (rationalExtend ℓ E Gℓ g)
    (fieldEmbeddingSectionHom k ℓ F G g) (fieldEmbeddingSectionHom k ℓ E G g)
    (rationalPoints_map_towerBaseChangeIso_rationalExtend k ℓ F G g)
    (rationalPoints_map_towerBaseChangeIso_rationalExtend k ℓ E G g)
    (fieldEmbeddingSectionHom_comp_apply k ℓ F E G g)

set_option maxHeartbeats 850000 in
/-- A split extension between direct upper base changes also extends the
Galois scalar-extension charts over an intermediate ground field. -/
theorem isGaloisScalarExtension_comp_rebased_splitTower
    [Normal ℓ F] [hmF : Mono (j_F).hom.hom.left] [hmE : Mono (j_E).hom.hom.left]
    [hmℓF : Mono (jℓF).hom.hom.left] [hmℓE : Mono (jℓE).hom.hom.left]
    (D : @KPApartmentData F _ T_F G_F j_F hmF affineF (IntegerValuation.order vF))
    (A : @KPApartmentData E _ T_E G_E j_E hmE affineE (IntegerValuation.order w))
    (hA : @KPApartmentData.GaloisStable k E _ _ _ T G _ j hmE (IntegerValuation.order w) A)
    (hTF : IsSplitTorus (T_F).toGrp) (hTℓF : IsSplitTorus (TℓF).toGrp)
    (n : ℕ) (u : D.Apartment → A.Apartment) (J : D.ReducedBuilding → A.ReducedBuilding)
    (hu : ∀ x, Restrict (u x).val = (x.val).rescale (n : ℝ))
    (hJ : ∀ x, J (D.apartmentMap x) = A.apartmentMap (u x))
    (hJs : ∀ g x, J (g • x) = fieldEmbeddingSectionHom k F E G g • J x)
    (hdir : ∀ (x : D.Apartment) (z : V T_F),
      u ((rootAnnihilator j_F).mkQ z +ᵥ x) =
        (rootAnnihilator j_E).mkQ ((cocharacterRealCongr t).symm
          (splitCocharacterBaseChange (K := E) T_F hTF ((n : ℝ) • z))) +ᵥ u x)
    (hinj : Function.Injective (fun y : A.Apartment => Restrict y.val))
    (C : @IntegerValuationBuildingData ℓ _ vℓ Gℓ affineℓ) (s : C.S ⟶ Tℓ) (m : ℕ)
    (H : C.ReducedBuilding → (D.transport qF pF sqF).ReducedBuilding)
    (hH : @IsGaloisScalarExtension ℓ _ F _ _ vℓ vF Gℓ affineℓ Tℓ jℓ hmℓF
      C s (D.transport qF pF sqF) m H) :
    @IsGaloisScalarExtension ℓ _ E _ _ vℓ w Gℓ affineℓ Tℓ jℓ hmℓE
      C s (A.transport qE pE sqE) (n * m)
      ((A.reducedBuildingTransportEquiv qE pE sqE) ∘ J ∘
        (D.reducedBuildingTransportEquiv qF pF sqF).symm ∘ H) := by
  let aF := D.apartmentTransportEquiv qF pF sqF
  let aE := A.apartmentTransportEquiv qE pE sqE
  let bF := D.reducedBuildingTransportEquiv qF pF sqF
  let bE := A.reducedBuildingTransportEquiv qE pE sqE
  refine ⟨hH.comp_eq, ?_, ?_⟩
  · intro g x
    change bE (J (bF.symm (H (g • x)))) = rationalExtend ℓ E Gℓ g • bE (J (bF.symm (H x)))
    rw [hH.equivariant, KPApartmentData.reducedBuildingTransportEquiv_symm_smul, hJs,
      A.reducedBuildingTransportEquiv_smul, rebased_rationalExtend]
  · obtain ⟨β, hβ, hbdir, hbfix⟩ := hH.apartment
    refine ⟨aE ∘ u ∘ aF.symm ∘ β, ?_, ?_, ?_⟩
    · intro x
      change bE (J (bF.symm (H (C.apartmentMap x)))) =
        (A.transport qE pE sqE).apartmentMap (aE (u (aF.symm (β x))))
      rw [hβ, KPApartmentData.reducedBuildingTransportEquiv_symm_apartmentMap,
        hJ, A.reducedBuildingTransportEquiv_apartmentMap]
    · intro x z
      change aE (u (aF.symm (β ((rootAnnihilator C.i).mkQ z +ᵥ x)))) =
        (rootAnnihilator jℓE).mkQ (((n * m : ℕ) : ℝ) • scalarExtensionDirection E s z)
          +ᵥ aE (u (aF.symm (β x)))
      rw [hbdir, KPApartmentData.apartmentTransportEquiv_symm_vadd, hdir,
        A.apartmentTransportEquiv_vadd]
      change (rootAnnihilator jℓE).mkQ (cocharacterRealCongr qE ((cocharacterRealCongr t).symm
        (splitCocharacterBaseChange (K := E) T_F hTF ((n : ℝ) •
          (cocharacterRealCongr qF).symm ((m : ℝ) • scalarExtensionDirection F s z))))) +ᵥ _ = _
      rw [splitCocharacterBaseChange_tower_rebase hTF hTℓF]
      rw [map_smul (cocharacterRealCongr qF), LinearEquiv.apply_symm_apply,
        smul_smul, Nat.cast_mul]
      simp only [map_smul]
      rw [scalarExtensionDirection_splitTower s hTℓF]
    · intro x τ
      let σ := τ.restrictNormal F
      let y := aF.symm (β x)
      have hσ : RootFunctionFamily.galoisAction k F T G (σ.restrictScalars k) y.val = y.val := by
        apply (RootFunctionFamily.galoisAction_tower_fixed_iff k ℓ F T G σ y.val).mp
        change RootFunctionFamily.galoisAction ℓ F Tℓ Gℓ σ (aF y).val = (aF y).val
        rw [show aF y = β x from aF.apply_symm_apply (β x)]
        exact hbfix x σ
      have hc (z : F) : τ.restrictScalars k (algebraMap F E z) =
          algebraMap F E (σ.restrictScalars k z) :=
        (AlgEquiv.restrictNormal_commutes τ F z).symm
      have hy : RootFunctionFamily.galoisAction k E T G (τ.restrictScalars k) (u y).val =
          (u y).val :=
        KPApartmentData.galoisFixed_of_splitTowerRestrict_aut A hA hinj (u y) (n : ℝ)
          (hu y) (σ.restrictScalars k) (τ.restrictScalars k) hc hσ
      exact (RootFunctionFamily.galoisAction_tower_fixed_iff k ℓ E T G τ (u y).val).mpr hy

end Langlands.Geometry.Building
