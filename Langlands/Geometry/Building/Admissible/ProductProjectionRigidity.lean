import Langlands.Geometry.Building.Admissible.ProductProjection
import Langlands.Geometry.Building.Admissible.QuotientChartComparison
import Langlands.Geometry.Building.Admissible.IsomorphismProof
import Langlands.Geometry.Building.FullValidity.DatumTransport.Building

/-! # The affine characterization of the projection of reduced buildings -/

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped Pointwise CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom (G ⊗ H).X.hom]
  (P : ValuationBuildingData (G ⊗ H)) (B : ValuationBuildingData G) (E : ValuationBuildingData H)

/-- Move the torus of the product building datum to the product of the chosen tori. -/
def withProductTorus : ValuationBuildingData (G ⊗ H) := by
  let j := productTorusInclusion B.i E.i
  let hj : IsMaximalSplitTorus j := B.isMaximalSplitTorus.tensor E.isMaximalSplitTorus
  let c := (maximalSplitTorusConjugacy F (G ⊗ H) P.isConnectedReductive).1
    P.S (CommGroupScheme.prod B.S E.S) P.i j P.isMaximalSplitTorus hj
  let e := c.choose_spec.choose
  let σ : P.S ≅ CommGroupScheme.prod B.S E.S :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  exact P.basedTransport σ ((G ⊗ H).innerIso c.choose) c.choose_spec.choose_spec

local instance productTorusMono (B : ValuationBuildingData G) (E : ValuationBuildingData H) :
    Mono (productTorusInclusion B.i E.i).hom.hom.left :=
  mono_of_isMaximalSplitTorus (B.isMaximalSplitTorus.tensor E.isMaximalSplitTorus)

local notation "D" => withProductTorus P B E
local notation "p" => rationalPoints.map (snd G H)

variable [Smooth G.X.hom] [Smooth H.X.hom] [Smooth (G ⊗ H).X.hom]

private theorem withProductTorus_pushforward :
    (D).apartment.productPushforward B.isMaximalSplitTorus.1.1 E.isMaximalSplitTorus.1.1 =
      E.apartment :=
  productPushforward_eq B E (D).apartment (D).centralizer (D).isOmegaCompatible

/-- The affine chart of the projection onto the second factor. -/
def productProjectionApartment : (D).Apartment →ᵃ[ℝ] E.Apartment :=
  KPApartmentData.productApartmentProjection B.isMaximalSplitTorus.1.1 E.isMaximalSplitTorus.1.1
    (D).apartment E.apartment (withProductTorus_pushforward P B E)

/-- The projection of the reduced building of a product onto that of its second factor. -/
def productProjection : (D).ReducedBuilding → E.ReducedBuilding :=
  KPApartmentData.productBuildingProjection B.isMaximalSplitTorus.1.1 E.isMaximalSplitTorus.1.1
    (D).apartment E.apartment (withProductTorus_pushforward P B E)

local notation "π" => productProjection P B E
local notation "a" => productProjectionApartment P B E

/-- The projection is equivariant for the projection on rational points. -/
theorem productProjection_smul (g : rationalPoints (G ⊗ H)) (y : (D).ReducedBuilding) :
    π (g • y) = p g • π y :=
  KPApartmentData.productBuildingProjection_smul B.isMaximalSplitTorus.1.1 E.isMaximalSplitTorus.1.1
    (D).apartment E.apartment (withProductTorus_pushforward P B E) g y

/-- The projection on reduced buildings is surjective. -/
theorem productProjection_surjective : Function.Surjective π :=
  KPApartmentData.productBuildingProjection_surjective B.isMaximalSplitTorus.1.1
    E.isMaximalSplitTorus.1.1 (D).apartment E.apartment (withProductTorus_pushforward P B E)

/-- The base apartment map commutes with the projection. -/
theorem productProjection_apartmentMap (x : (D).Apartment) :
    π ((D).apartmentMap x) = E.apartmentMap (a x) :=
  KPApartmentData.productBuildingProjection_apartmentMap B.isMaximalSplitTorus.1.1
    E.isMaximalSplitTorus.1.1 (D).apartment E.apartment (withProductTorus_pushforward P B E) x

/-- The projection has a surjective affine chart on every apartment. -/
theorem productProjection_hasSurjectiveAffineCharts : HasSurjectiveAffineCharts D E π := by
  intro g
  refine ⟨p g, a, KPApartmentData.productApartmentProjection_surjective B.isMaximalSplitTorus.1.1
    E.isMaximalSplitTorus.1.1 (D).apartment E.apartment (withProductTorus_pushforward P B E),
    fun x => ?_⟩
  change π (g • (D).apartmentMap x) = p g • E.apartmentMap (a x)
  rw [productProjection_smul, productProjection_apartmentMap]

variable {Ψ : (withProductTorus P B E).ReducedBuilding → E.ReducedBuilding}

/-- A map equivariant along the product projection with an affine chart into the target
base apartment is the projection. Cocharacters determine the linear part, and normalizer
reflections remove any translation difference. -/
theorem eq_productProjection_of_baseChart
    (R : RelativeRootReflectionData E.i) (hInj : Function.Injective E.apartmentMap)
    (he : ∀ (g : rationalPoints (G ⊗ H)) y, Ψ (g • y) = p g • Ψ y)
    (b : (D).Apartment →ᵃ[ℝ] E.Apartment)
    (hb : ∀ x, Ψ ((D).apartmentMap x) = E.apartmentMap (b x)) : Ψ = π := by
  let φ := CommGroupScheme.prodSnd B.S E.S
  have hφ : (D).i ≫ snd G H = CommGroupScheme.groupHom φ ≫ E.i ≫ (H.innerIso 1).hom := by
    rw [innerIso_one_hom, Category.comp_id]
    exact productTorusInclusion_snd (i := B.i) (j := E.i)
  have hb_vadd := affine_chart_map_vadd_of_equivariant (B := D) (B' := E) (f := snd G H)
    he hInj hφ b (fun x => by simpa only [translatedApartmentMap_one] using hb x)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (D).Apartment)
  let c : TranslationSpace E.i := b x₀ -ᵥ a x₀
  have hbe (y : (D).Apartment) : b y = c +ᵥ a y := by
    obtain ⟨v, hv⟩ := (rootAnnihilator (D).i).mkQ_surjective (y -ᵥ x₀)
    change (Submodule.Quotient.mk v : TranslationSpace (D).i) = y -ᵥ x₀ at hv
    have hb' := hb_vadd v x₀
    have ha' := KPApartmentData.productApartmentProjection_vadd B.isMaximalSplitTorus.1.1
      E.isMaximalSplitTorus.1.1 (D).apartment E.apartment (withProductTorus_pushforward P B E) x₀ v
    change a ((Submodule.Quotient.mk v : TranslationSpace (D).i) +ᵥ x₀) =
      (Submodule.Quotient.mk (cocharacterMapReal φ v) : TranslationSpace E.i) +ᵥ a x₀ at ha'
    rw [hv, vsub_vadd] at hb' ha'
    rw [hb', ha', vadd_comm c, show c +ᵥ a x₀ = b x₀ from vsub_vadd _ _]
    rfl
  have hb_smul (n : normalizerPoints (D).i) (x : (D).Apartment) :
      b (n • x) = productNormalizerSnd B.isMaximalSplitTorus.1.1 n • b x := by
    apply hInj
    rw [← hb, ← E.normalizer_smul_apartmentMap, ← hb, ← (D).normalizer_smul_apartmentMap, he]
    rfl
  have hfix (n : normalizerPoints E.i) : translationAction E.i n c = c := by
    let m : normalizerPoints (D).i := productNormalizerInr (i := B.i) n
    have hb' := hb_smul m x₀
    have ha' : a (m • x₀) = productNormalizerSnd B.isMaximalSplitTorus.1.1 m • a x₀ :=
      KPApartmentData.productApartmentProjection_smul B.isMaximalSplitTorus.1.1
        E.isMaximalSplitTorus.1.1 (D).apartment E.apartment (withProductTorus_pushforward P B E)
        m x₀
    rw [productNormalizerSnd_inr] at hb' ha'
    rw [hbe, hbe, ha', KPApartmentData.smul_vadd] at hb'
    exact (vadd_right_cancel _ hb').symm
  have hc := eq_zero_of_forall_translationAction_eq R hfix
  refine eq_of_map_smul_of_apartmentMap (B := D) (f := snd G H) he
    (productProjection_smul P B E) (fun x => ?_)
  rw [hb, productProjection_apartmentMap, hbe, hc, zero_vadd]

/-- A surjective affine chart into any target apartment suffices for rigidity. The target
split torus preserves that apartment, since it is the image of the product apartment. -/
theorem eq_productProjection_of_surjectiveChart
    (R : RelativeRootReflectionData E.i) (hInj : Function.Injective E.apartmentMap)
    (hN : E.HasNormalizerApartmentStabilizer)
    (he : ∀ (g : rationalPoints (G ⊗ H)) y, Ψ (g • y) = p g • Ψ y)
    {h : rationalPoints H} (b : (D).Apartment →ᵃ[ℝ] E.Apartment) (hbs : Function.Surjective b)
    (hb : ∀ x, Ψ ((D).apartmentMap x) = E.translatedApartmentMap h (b x)) : Ψ = π := by
  have hImage : Ψ '' (D).apartmentImage = h • E.apartmentImage := by
    simpa only [one_smul] using image_apartment_of_surjective_chart (B := D) (B' := E) (g := 1) hbs
      (fun x => by simpa only [translatedApartmentMap_one] using hb x)
  have hs (s : rationalPoints E.S.toGrp) :
      rationalPoints.map E.i s • (h • E.apartmentImage) = h • E.apartmentImage := by
    let s' := rationalPoints.map (CommGroupScheme.groupHom (CommGroupScheme.prodInr B.S E.S)) s
    have hproj : p (rationalPoints.map (D).i s') = rationalPoints.map E.i s := by
      change p (rationalPoints.map (productTorusInclusion B.i E.i) s') = _
      dsimp only [s']
      rw [← inrPoints_map_torus (i := B.i) (j := E.i) s, inrPoints, map_prodInr_snd]
    rw [← hImage, ← hproj,
      ← image_smul_of_map_smul (B := D) (B' := E) (he (rationalPoints.map (D).i s')),
      torusPoint_smul_apartment]
  have hY : E.IsApartment (h • E.apartmentImage) := ⟨h, rfl⟩
  have hh : (1 : rationalPoints H)⁻¹ * h ∈ normalizerPoints E.i :=
    (E.smul_apartmentImage_eq_iff hN h 1).1 (by
      rw [one_smul]
      exact hY.eq_apartmentImage_of_torus_stable hN hs)
  let t := E.apartmentChartTransition h 1 hh
  refine eq_productProjection_of_baseChart P B E R hInj he (t.toAffineMap.comp b) (fun x => ?_)
  rw [hb, AffineMap.comp_apply]
  change E.translatedApartmentMap h (b x) = E.apartmentMap (t (b x))
  simpa only [translatedApartmentMap_one] using (E.translatedApartmentMap_transition h 1 hh (b x)).symm

end Langlands.Geometry.Building.ValuationBuildingData
