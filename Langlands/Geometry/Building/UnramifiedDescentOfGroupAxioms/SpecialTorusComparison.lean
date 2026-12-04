import Langlands.Geometry.Building.UnramifiedDescentOfGroupAxioms.ApartmentIndependence
import Langlands.Geometry.Building.UnramifiedTorusUnitFixedApartmentProof
import Langlands.Geometry.Building.ConjugateApartmentGaloisComparison
import Langlands.Geometry.Building.TorusUnitFixationTransport
import Langlands.Geometry.Building.IntegerValuationBuildingBasedTransport
import Langlands.Geometry.Building.UnramifiedDescentOfGroupAxiomsStatement
import Langlands.Geometry.Building.SpecialTorusExistenceProof

/-! # Fixed-apartment and affine-root comparison for every special torus -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.UnramifiedBuildingDescent

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "𝕂" => inertiaFixedField F
local notation "G_K" => baseChanged F 𝕂 G
local notation "b" => algebraBaseMap F 𝕂
local notation "vK" => MaximalUnramified.valuation F

private instance extendedAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

omit [IsAffineHom G.X.hom] in
private theorem baseChange_factor {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : S.toGrp ⟶ G} {j : T.toGrp ⟶ G} {f : S ⟶ T}
    (hf : CommGroupScheme.groupHom f ≫ j = i) :
    CommGroupScheme.groupHom ((CommGroupScheme.baseChange b).map f) ≫
      (GroupScheme.baseChange b).map j = (GroupScheme.baseChange b).map i := by
  rw [← hf, Functor.map_comp]
  rfl

set_option maxHeartbeats 400000 in
/-- The two quotient actions detect the same fixed points of the upper building. -/
private theorem semilinearFixed_iff_galoisQuotientFixed
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (hGK : IsConnectedReductive G_K)
    (hi : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i))
    [Mono ((GroupScheme.baseChange b).map i).hom.hom.left]
    (A : KPApartmentData (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i) (IntegerValuation.order vK))
    (Z : CentralizerDatum (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i))
    (h6 : IntegerValuation.IsOmegaCompatible vK A Z)
    (hA : KPApartmentData.GaloisStable F 𝕂 i A) (y : A.ReducedBuilding) :
    (∀ σ : 𝕂 ≃ₐ[F] 𝕂, (semilinearData i hGK hi Z h6 hA).action σ y = y) ↔
      ∀ σ : 𝕂 ≃ₐ[F] 𝕂, KPApartmentData.galoisQuotientAction F 𝕂 i A hA σ y = y := by
  rename_i fieldF valF topF localF affine monoI
  apply forall_congr'
  intro σ
  have compare := @semilinearData_action_apply F fieldF valF topF localF G affine T i hGK hi
    monoI A Z h6 hA σ y
  dsimp +instances only [buildingData, IntegerValuationBuildingData.ReducedBuilding] at compare ⊢
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact ⟨fun h => compare.symm.trans h, fun h => compare.trans h⟩

set_option maxHeartbeats 400000 in
/-- Fixedness of a translated apartment point under the two quotient actions. -/
private theorem semilinearFixed_translated_iff
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (hGK : IsConnectedReductive G_K)
    (hi : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i))
    [Mono ((GroupScheme.baseChange b).map i).hom.hom.left]
    (A : KPApartmentData (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i) (IntegerValuation.order vK))
    (Z : CentralizerDatum (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i))
    (h6 : IntegerValuation.IsOmegaCompatible vK A Z)
    (hA : KPApartmentData.GaloisStable F 𝕂 i A) (g : rationalPoints G_K) (y : A.Apartment) :
    (∀ σ : 𝕂 ≃ₐ[F] 𝕂, KPApartmentData.galoisQuotientAction F 𝕂 i A hA σ (g • A.apartmentMap y) =
        g • A.apartmentMap y) ↔
      ∀ σ : 𝕂 ≃ₐ[F] 𝕂, (semilinearData i hGK hi Z h6 hA).action σ
        ((buildingData i hGK hi A Z h6).translatedApartmentMap g y) =
          (buildingData i hGK hi A Z h6).translatedApartmentMap g y := by
  rename_i fieldF valF topF localF affine monoI
  have fixed := @semilinearFixed_iff_galoisQuotientFixed F fieldF valF topF localF G affine T i hGK hi
    monoI A Z h6 hA (g • A.apartmentMap y)
  dsimp +instances only [buildingData, IntegerValuationBuildingData.ReducedBuilding] at fixed
  dsimp +instances only [buildingData, IntegerValuationBuildingData.Apartment,
    IntegerValuationBuildingData.ReducedBuilding, IntegerValuationBuildingData.translatedApartmentMap,
    IntegerValuationBuildingData.apartmentMap]
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact fixed.symm

set_option maxHeartbeats 400000 in
/-- The range of the reference chart is the set of coefficient-fixed apartment points. -/
private theorem referenceApartment_galoisQuotient_range (B : ValuationBuildingData G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (hGK : IsConnectedReductive G_K)
    (hi : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i))
    [Mono ((GroupScheme.baseChange b).map i).hom.hom.left]
    (A : KPApartmentData (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i) (IntegerValuation.order vK))
    (Z : CentralizerDatum (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i))
    (h6 : IntegerValuation.IsOmegaCompatible vK A Z)
    (hA : KPApartmentData.GaloisStable F 𝕂 i A)
    (H : ReferenceApartmentDescent B (buildingData i hGK hi A Z h6)
      (semilinearData i hGK hi Z h6 hA)) :
    Set.range H.apartment = {x : A.Apartment | ∀ σ : 𝕂 ≃ₐ[F] 𝕂,
      KPApartmentData.galoisQuotientAction F 𝕂 i A hA σ (A.apartmentMap x) = A.apartmentMap x} := by
  rename_i fieldF valF topF localF affine monoI
  apply Set.ext
  intro x
  have range := H.apartment_range
  dsimp +instances only [buildingData, IntegerValuationBuildingData.Apartment,
    IntegerValuationBuildingData.ReducedBuilding, IntegerValuationBuildingData.apartmentMap] at range
  have rangeAt := Set.ext_iff.mp range x
  have fixed := @semilinearFixed_iff_galoisQuotientFixed F fieldF valF topF localF G affine T i hGK hi
    monoI A Z h6 hA (A.apartmentMap x)
  dsimp +instances only [buildingData, IntegerValuationBuildingData.ReducedBuilding] at fixed
  dsimp only [Set.mem_ofPred_eq] at rangeAt ⊢
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances refine rangeAt.trans ?_
  exact fixed

set_option maxHeartbeats 400000 in
/-- A point fixed by coefficient conjugation and the common split torus units
    is the image of a point in the lower reference apartment. -/
private theorem referenceApartment_preimage_of_fixed_units (B : ValuationBuildingData G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (f : B.S ⟶ T) (hf : CommGroupScheme.groupHom f ≫ i = B.i)
    (hGK : IsConnectedReductive G_K)
    (hi : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i))
    [Mono ((GroupScheme.baseChange b).map i).hom.hom.left]
    (A : KPApartmentData (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i) (IntegerValuation.order vK))
    (Z : CentralizerDatum (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i))
    (h6 : IntegerValuation.IsOmegaCompatible vK A Z)
    (hA : KPApartmentData.GaloisStable F 𝕂 i A)
    (H : ReferenceApartmentDescent B (buildingData i hGK hi A Z h6)
      (semilinearData i hGK hi Z h6 hA))
    (y : A.ReducedBuilding)
    (hy : ∀ σ : 𝕂 ≃ₐ[F] 𝕂, KPApartmentData.galoisQuotientAction F 𝕂 i A hA σ y = y)
    (hu : IsFixedByUnramifiedTorusUnits F B.i y) :
    ∃ w, H.embedding (B.apartmentMap w) = y := by
  rename_i fieldF valF topF localF affine monoI
  have pointFixed := unramifiedTorusUnitFixedApartment
  unfold UnramifiedTorusUnitFixedApartmentStatement at pointFixed
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances
      obtain ⟨z, _, hz⟩ := @pointFixed F fieldF valF topF localF G B.isConnectedReductive
        B.S B.i B.isMaximalSplitTorus T i f hf hi A Z h6 hA y hy hu
  have range := @referenceApartment_galoisQuotient_range F fieldF valF topF localF G affine B T i
    hGK hi monoI A Z h6 hA H
  have hz' : z ∈ Set.range H.apartment := by
    apply (Set.ext_iff.mp range z).mpr
    intro σ
    let action := KPApartmentData.galoisQuotientAction F 𝕂 i A hA σ
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact (congrArg action hz).trans ((hy σ).trans hz.symm)
  obtain ⟨w, hw⟩ := hz'
  have compatible := H.apartment_compatible w
  dsimp +instances only [buildingData, IntegerValuationBuildingData.ReducedBuilding,
    IntegerValuationBuildingData.apartmentMap] at compatible
  let map := A.apartmentMap
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact ⟨w, compatible.trans ((congrArg map hw).trans hz)⟩

set_option maxHeartbeats 400000 in
/-- An equivariant chart whose apartment image is fixed by the coefficient action and
    the common split torus units agrees with the reference descent on that apartment. -/
private theorem referenceApartment_agrees_with_fixed_chart (B : ValuationBuildingData G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (f : B.S ⟶ T) (hf : CommGroupScheme.groupHom f ≫ i = B.i)
    (hGK : IsConnectedReductive G_K)
    (hi : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i))
    [Mono ((GroupScheme.baseChange b).map i).hom.hom.left]
    (A : KPApartmentData (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i) (IntegerValuation.order vK))
    (Z : CentralizerDatum (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i))
    (h6 : IntegerValuation.IsOmegaCompatible vK A Z)
    (hA : KPApartmentData.GaloisStable F 𝕂 i A)
    (H : ReferenceApartmentDescent B (buildingData i hGK hi A Z h6)
      (semilinearData i hGK hi Z h6 hA))
    (e : B.ReducedBuilding → A.ReducedBuilding) (g : rationalPoints G_K)
    (a : B.Apartment →ᵃ[ℝ] A.Apartment)
    (he : ∀ (k : rationalPoints G) (x : B.ReducedBuilding),
      e (k • x) = rationalExtend F 𝕂 G k • e x)
    (ha : ∀ x, e (B.apartmentMap x) = g • A.apartmentMap (a x))
    (hfixed : ∀ (σ : 𝕂 ≃ₐ[F] 𝕂) (x : B.Apartment),
      KPApartmentData.galoisQuotientAction F 𝕂 i A hA σ (e (B.apartmentMap x)) =
        e (B.apartmentMap x))
    (hunits : ∀ x, IsFixedByUnramifiedTorusUnits F B.i (e (B.apartmentMap x))) :
    ∀ x, H.embedding (B.apartmentMap x) = e (B.apartmentMap x) := by
  rename_i fieldF valF topF localF affine monoI
  have himage (x : B.Apartment) : ∃ w, H.embedding (B.apartmentMap w) = e (B.apartmentMap x) := by
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances
        exact @referenceApartment_preimage_of_fixed_units F fieldF valF topF localF G affine B T i
          f hf hGK hi monoI A Z h6 hA H (e (B.apartmentMap x)) (fun σ => hfixed σ x) (hunits x)
  have agree := @ReferenceApartmentDescent.eq_on_apartment_of_affine_chart F fieldF valF topF localF
    G affine B _ _ H
  dsimp +instances only [buildingData, IntegerValuationBuildingData.ReducedBuilding,
    IntegerValuationBuildingData.Apartment, IntegerValuationBuildingData.apartmentMap] at agree
  have hfactor := baseChange_factor hf
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact agree ((CommGroupScheme.baseChange b).map f) hfactor e g a he ha himage

set_option maxHeartbeats 400000 in
/-- Affine-root restriction commutes with pulling the apartment chart back along a based isomorphism. -/
private theorem restrictedRoots_comp_apartmentTransport
    {L : Type u} [Field L] {G₁ : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom G₁.X.hom]
    {S T : CommGroupScheme (Spec (CommRingCat.of L))} {i : S.toGrp ⟶ G₁} {j : T.toGrp ⟶ G₁}
    [Mono i.hom.hom.left] [Mono j.hom.hom.left] {ω : Lˣ → ℝ}
    (A : KPApartmentData i ω) (t : S ≅ T) (p : G₁ ≅ G₁)
    (ht : i ≫ p.hom = CommGroupScheme.groupHom t.hom ≫ j)
    {V P : Type u} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (apartment' : P →ᵃ[ℝ] (A.transport t p ht).Apartment) :
    AffineRootSystem.restrictedRoots
        ((A.apartmentTransportAffineEquiv t p ht).symm.toAffineMap.comp apartment') A.affineRoots =
      AffineRootSystem.restrictedRoots apartment' (A.transport t p ht).affineRoots := by
  let a := (A.apartmentTransportAffineEquiv t p ht).symm.toAffineMap.comp apartment'
  apply Set.ext
  intro ψ
  have hp (φ : A.Apartment →ᵃ[ℝ] ℝ) :
      (A.affineFunctionalTransportEquiv t p ht φ).comp apartment' = φ.comp a := rfl
  constructor
  · rintro ⟨φ, hφ, heq, hne⟩
    exact ⟨A.affineFunctionalTransportEquiv t p ht φ,
      (A.mem_affineRoots_transport_iff t p ht φ).mpr hφ, (hp φ).trans heq, hne⟩
  · rintro ⟨φ', hφ', heq, hne⟩
    obtain ⟨φ, rfl⟩ := (A.affineFunctionalTransportEquiv t p ht).surjective φ'
    exact ⟨φ, (A.mem_affineRoots_transport_iff t p ht φ).mp hφ', (hp φ).symm.trans heq, hne⟩

/-- The pullback of a fixed-point chart along equivalences has the transported fixed range. -/
private theorem range_of_action_transport {P X X' Y Y' Idx : Type*}
    (a : P → X) (a' : P → X') (r : X ≃ X') (R : Y' ≃ Y)
    (q : X → Y) (q' : X' → Y') (act : Idx → Y → Y) (act' : Idx → Y' → Y')
    (ha : ∀ x, r (a x) = a' x) (hchart : ∀ x, R (q' (r x)) = q x)
    (hact : ∀ σ y, act σ (R y) = R (act' σ y))
    (h : Set.range a' = {x | ∀ σ, act' σ (q' x) = q' x}) :
    Set.range a = {x | ∀ σ, act σ (q x) = q x} := by
  ext x
  have hrange : x ∈ Set.range a ↔ r x ∈ Set.range a' := by
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w, (ha w).symm⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, r.injective ((ha w).trans hw)⟩
  rw [hrange, h]
  change (∀ σ, act' σ (q' (r x)) = q' (r x)) ↔ ∀ σ, act σ (q x) = q x
  rw [← hchart x]
  exact forall_congr' fun σ => by rw [hact]; exact R.injective.eq_iff.symm

/-- Inverting the based apartment transport pulls the derivative back by the inverse
    torus isomorphism on cocharacters. -/
private theorem transportedApartment_linear_comp
    {L : Type u} [Field L] {G₁ : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom G₁.X.hom]
    {D S T : CommGroupScheme (Spec (CommRingCat.of L))} {i : S.toGrp ⟶ G₁} {j : T.toGrp ⟶ G₁}
    [Mono i.hom.hom.left] [Mono j.hom.hom.left] {ω : Lˣ → ℝ}
    (A : KPApartmentData i ω) (t : S ≅ T) (p : G₁ ≅ G₁)
    (ht : i ≫ p.hom = CommGroupScheme.groupHom t.hom ≫ j)
    {W V₀ P : Type u} [AddCommGroup W] [Module ℝ W] [AddCommGroup V₀] [Module ℝ V₀]
    [AddTorsor V₀ P]
    (a' : P →ᵃ[ℝ] (A.transport t p ht).Apartment) (l : W →ₗ[ℝ] V₀)
    (f : D ⟶ T) (s : W →ₗ[ℝ] V D)
    (h : a'.linear.comp l = (rootAnnihilator j).mkQ.comp ((cocharacterMapReal f).comp s)) :
    ((A.apartmentTransportAffineEquiv t p ht).symm.toAffineMap.comp a').linear.comp l =
      (rootAnnihilator i).mkQ.comp ((cocharacterMapReal (f ≫ t.inv)).comp s) := by
  apply LinearMap.ext
  intro w
  let r := translationSpaceTransportEquiv t p ht
  apply r.injective
  change r (r.symm (a'.linear (l w))) =
    r (Submodule.Quotient.mk (cocharacterMapReal (f ≫ t.inv) (s w)))
  rw [LinearEquiv.apply_symm_apply]
  have hl := LinearMap.congr_fun h w
  change a'.linear (l w) = Submodule.Quotient.mk (cocharacterMapReal f (s w)) at hl
  refine hl.trans ((translationSpaceTransportEquiv_mk t p ht _).trans ?_).symm
  congr 1
  generalize s w = z
  induction z using TensorProduct.inductionOn with
  | tmul c ν => simp only [cocharacterMapReal_tmul, cocharacterRealCongr_tmul,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  | add x y hx hy => simp only [map_add, hx, hy]

set_option maxHeartbeats 500000 in
/-- A special torus containing the reference split torus gives another chart
of the same fixed apartment, with the cocharacter derivative and root pullback. -/
theorem compareSpecialTorus (B : ValuationBuildingData G)
    (hB : ∃ R : B.PolysimplicialRealization, B.SatisfiesBuildingAxiom R)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (f : B.S ⟶ T) (hf : CommGroupScheme.groupHom f ≫ i = B.i)
    (hGK : IsConnectedReductive G_K)
    (hi : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i))
    [Mono ((GroupScheme.baseChange b).map i).hom.hom.left]
    (A : KPApartmentData (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i) (IntegerValuation.order vK))
    (Z : CentralizerDatum (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i))
    (h6 : IntegerValuation.IsOmegaCompatible vK A Z)
    (hA : KPApartmentData.GaloisStable F 𝕂 i A)
    (H : ReferenceApartmentDescent B (buildingData i hGK hi A Z h6)
      (semilinearData i hGK hi Z h6 hA))
    {U : CommGroupScheme (Spec (CommRingCat.of F))} (j : U.toGrp ⟶ G)
    (f' : B.S ⟶ U) (hf' : CommGroupScheme.groupHom f' ≫ j = B.i)
    (hj : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange b).obj U)
      ((GroupScheme.baseChange b).map j)) :
    let C := buildingData i hGK hi A Z h6
    let Γ := semilinearData i hGK hi Z h6 hA
    ∃ (g : rationalPoints G_K) (t : C.S ≅ (CommGroupScheme.baseChange b).obj U)
      (a : B.Apartment →ᵃ[ℝ] C.Apartment),
      C.i ≫ ((G_K).innerIso g).hom =
        CommGroupScheme.groupHom t.hom ≫ (GroupScheme.baseChange b).map j ∧
      Function.Injective a ∧
      (∀ x, H.embedding (B.apartmentMap x) = C.translatedApartmentMap g (a x)) ∧
      Set.range a = {y | ∀ σ : 𝕂 ≃ₐ[F] 𝕂,
        Γ.action σ (C.translatedApartmentMap g y) = C.translatedApartmentMap g y} ∧
      a.linear.comp (rootAnnihilator B.i).mkQ =
        (rootAnnihilator C.i).mkQ.comp
          ((cocharacterMapReal ((CommGroupScheme.baseChange b).map f' ≫ t.inv)).comp
            (splitCocharacterBaseChange (K := 𝕂) B.S
              B.isMaximalSplitTorus.isSplitSubtorus.1).toLinearMap) ∧
      AffineRootSystem.restrictedRoots a C.affineRoots = B.affineRoots := by
  rename_i fieldF valF topF localF affine monoI
  intro C Γ
  have monoJ : Mono ((GroupScheme.baseChange b).map j).hom.hom.left := mono_of_isMaximalSplitTorus hj
  obtain ⟨g, t₀, ht₀⟩ := (maximalSplitTorusConjugacy 𝕂 G_K hGK).1
    ((CommGroupScheme.baseChange b).obj T) ((CommGroupScheme.baseChange b).obj U)
    ((GroupScheme.baseChange b).map i) ((GroupScheme.baseChange b).map j) hi hj
  let t := CommGroupScheme.isoOfGroupIso t₀
  let p := (G_K).innerIso g
  have ht : (GroupScheme.baseChange b).map i ≫ p.hom =
      CommGroupScheme.groupHom t.hom ≫ (GroupScheme.baseChange b).map j := ht₀
  let A' := A.transport t p ht
  let Z' := Z.basedTransport t p ht
  have h6' : IntegerValuation.IsOmegaCompatible vK A' Z' :=
    h6.transport_basedIso vK Z Z' t p ht
  have hA' : KPApartmentData.GaloisStable F 𝕂 j A' :=
    KPApartmentData.galoisStable_transport_inner F 𝕂 i j t g ht A hA
  let C' := buildingData j hGK hj A' Z' h6'
  obtain ⟨H'⟩ := @referenceApartmentDescent F fieldF valF topF localF G affine B hB
    U j f' hf' hGK hj monoJ A' Z' h6' hA'
  let R := A.conjugateReducedBuildingEquiv t g ht
  let r := A.apartmentTransportAffineEquiv t p ht
  let embedding' : B.ReducedBuilding → A'.ReducedBuilding := by
    have h := H'.embedding
    dsimp +instances only [buildingData, IntegerValuationBuildingData.ReducedBuilding] at h
    exact h
  let apartment' : B.Apartment →ᵃ[ℝ] A'.Apartment := by
    have h := H'.apartment
    dsimp +instances only [buildingData, IntegerValuationBuildingData.Apartment] at h
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact h
  let e (x : B.ReducedBuilding) := R (embedding' x)
  let a := r.symm.toAffineMap.comp apartment'
  have he (k : rationalPoints G) (x : B.ReducedBuilding) :
      e (k • x) = rationalExtend F 𝕂 G k • e x := by
    have he := H'.equivariant k x
    dsimp +instances only [buildingData, IntegerValuationBuildingData.ReducedBuilding] at he
    have transport := A.conjugateReducedBuildingEquiv_smul t g ht (rationalExtend F 𝕂 G k)
      (embedding' x)
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact (congrArg R he).trans transport
  let translated (x : A.Apartment) := g • A.apartmentMap x
  have hr (x : A.Apartment) : R (A'.apartmentMap (r x)) = translated x := by
    have h := A.conjugateApartmentMap_transport t g ht x
    dsimp +instances only [KPApartmentData.conjugateApartmentMap] at h
    dsimp +instances only [R, r, translated, KPApartmentData.apartmentTransportAffineEquiv]
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact h
  have ha (x : B.Apartment) : e (B.apartmentMap x) = translated (a x) := by
    have compatible := H'.apartment_compatible x
    dsimp +instances only [buildingData, IntegerValuationBuildingData.apartmentMap,
      IntegerValuationBuildingData.ReducedBuilding] at compatible
    let project (y : A'.Apartment) := R (A'.apartmentMap y)
    have cancel := congrArg project (r.apply_symm_apply (apartment' x))
    have translated := hr (a x)
    dsimp +instances only [a, AffineMap.comp_apply, AffineEquiv.coe_toAffineMap] at translated ⊢
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances
        exact (congrArg R compatible).trans (cancel.symm.trans translated)
  let action := KPApartmentData.galoisQuotientAction F 𝕂 i A hA
  let action' := KPApartmentData.galoisQuotientAction F 𝕂 j A' hA'
  have hR (σ : 𝕂 ≃ₐ[F] 𝕂) (x : A'.ReducedBuilding) :
      action σ (R x) = R (action' σ x) :=
    KPApartmentData.conjugateReducedBuildingEquiv_galois F 𝕂 i j t g ht A hA hA' σ x
  have hfixed (σ : 𝕂 ≃ₐ[F] 𝕂) (x : B.ReducedBuilding) : action σ (e x) = e x := by
    have fixed := H'.fixed σ x
    have compare := @semilinearData_action_apply F fieldF valF topF localF G affine U j hGK hj
      monoJ A' Z' h6' hA' σ (embedding' x)
    dsimp +instances only [buildingData, IntegerValuationBuildingData.ReducedBuilding] at fixed compare
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances
        exact (hR σ (embedding' x)).trans (congrArg R (compare.symm.trans fixed))
  have hunits (x : B.Apartment) : IsFixedByUnramifiedTorusUnits F B.i (e (B.apartmentMap x)) := by
    have units := H'.torus_units x
    unfold IsFixedByUnramifiedTorusUnits at units ⊢
    dsimp +instances only [buildingData, IntegerValuationBuildingData.ReducedBuilding] at units
    have transport := A.isFixedByScalarTorusUnits_conjugateReducedBuildingEquiv_iff t g ht vK B.i
      (embedding' (B.apartmentMap x))
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact transport.mpr units
  have heq : ∀ x, H.embedding (B.apartmentMap x) = e (B.apartmentMap x) := by
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances
        exact @referenceApartment_agrees_with_fixed_chart F fieldF valF topF localF G affine
          B T i f hf hGK hi monoI A Z h6 hA H e g a he ha (fun σ x => hfixed σ (B.apartmentMap x)) hunits
  have range' := @referenceApartment_galoisQuotient_range F fieldF valF topF localF G affine B U j
    hGK hj monoJ A' Z' h6' hA' H'
  dsimp +instances only [buildingData, IntegerValuationBuildingData.Apartment] at range'
  have hchart (w : B.Apartment) : r (a w) = apartment' w :=
    r.apply_symm_apply (apartment' w)
  have range := range_of_action_transport a apartment' r.toEquiv R translated A'.apartmentMap
    (fun σ y => action σ y) (fun σ y => action' σ y) hchart hr hR range'
  have hfactor' := baseChange_factor hf'
  have hl := @apartment_linear_comp_mkQ F fieldF valF topF localF G affine B C'
    ((CommGroupScheme.baseChange b).map f') hfactor'
    H'.embedding H'.apartment H'.equivariant H'.apartment_compatible
  dsimp +instances only [C', buildingData, IntegerValuationBuildingData.Apartment] at hl
  let scalar := (splitCocharacterBaseChange (K := 𝕂) B.S
    B.isMaximalSplitTorus.isSplitSubtorus.1).toLinearMap
  have linear : a.linear.comp (rootAnnihilator B.i).mkQ =
      (rootAnnihilator ((GroupScheme.baseChange b).map i)).mkQ.comp
        ((cocharacterMapReal ((CommGroupScheme.baseChange b).map f' ≫ t.inv)).comp scalar) := by
    refine transportedApartment_linear_comp (L := 𝕂) (G₁ := G_K) (P := B.Apartment)
      (V₀ := TranslationSpace B.i) (W := V B.S) A t p ht apartment'
      (rootAnnihilator B.i).mkQ ((CommGroupScheme.baseChange b).map f') scalar ?_
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact hl
  have ainj : Function.Injective a := by
    have hinj := H'.apartment_injective
    unfold Function.Injective at hinj ⊢
    dsimp +instances only [buildingData, IntegerValuationBuildingData.Apartment] at hinj
    intro x y h
    have hrxy := congrArg (fun z : A.Apartment => r z) h
    have hxy := (hchart x).symm.trans (hrxy.trans (hchart y))
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact hinj hxy
  have hrange : Set.range a = {y | ∀ σ : 𝕂 ≃ₐ[F] 𝕂,
      Γ.action σ (C.translatedApartmentMap g y) = C.translatedApartmentMap g y} :=
    range.trans (Set.ext fun y => semilinearFixed_translated_iff i hGK hi A Z h6 hA g y)
  dsimp +instances only [C, buildingData, IntegerValuationBuildingData.Apartment,
    IntegerValuationBuildingData.ReducedBuilding, IntegerValuationBuildingData.translatedApartmentMap,
    IntegerValuationBuildingData.apartmentMap, IntegerValuationBuildingData.affineRoots]
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances refine ⟨g, t, a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have conjugacy := ht
    dsimp +instances only [p, CommGroupScheme.baseChange] at conjugacy ⊢
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact conjugacy
  · set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact ainj
  · intro x
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact (heq x).trans (ha x)
  · exact hrange
  · set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact linear
  · have transported := restrictedRoots_comp_apartmentTransport (L := 𝕂) (G₁ := G_K)
      (P := B.Apartment) A t p ht apartment'
    have roots := H'.roots
    dsimp +instances only [C', buildingData, IntegerValuationBuildingData.affineRoots] at roots
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact transported.trans roots

set_option maxHeartbeats 400000 in
/-- Translation by a rational point preserves the fixed locus in a translated chart. -/
private theorem fixedTranslatedApartment_eq
    {C : MaximalUnramified.BuildingData F G_K}
    (Γ : MaximalUnramified.SemilinearApartmentData (G := G) C)
    (g : rationalPoints G) (k : rationalPoints G_K) :
    let gK := rationalExtend F 𝕂 G g
    {y : C.Apartment | ∀ σ : 𝕂 ≃ₐ[F] 𝕂, Γ.action σ (C.translatedApartmentMap k y) =
      C.translatedApartmentMap k y} =
    {y : C.Apartment | ∀ σ : 𝕂 ≃ₐ[F] 𝕂, Γ.action σ (C.translatedApartmentMap (gK * k) y) =
      C.translatedApartmentMap (gK * k) y} := by
  intro gK
  apply Set.ext
  intro y
  let z := C.translatedApartmentMap k y
  let z' := C.translatedApartmentMap (gK * k) y
  have hm : z' = gK • z := mul_smul _ _ _
  change (∀ σ, Γ.action σ z = z) ↔ ∀ σ, Γ.action σ z' = z'
  apply forall_congr'
  intro σ
  have hσ := Γ.action_smul σ gK z
  have hgK := rationalConjugate_rationalExtend F 𝕂 G σ g
  rw [hgK] at hσ
  rw [hm, hσ]
  exact (MulAction.injective gK).eq_iff.symm

set_option maxHeartbeats 400000 in
/-- Transport the reference comparison to every rationally translated lower apartment. -/
theorem hasUnramifiedApartmentComparison (D : KPBuildingDatum G)
    (hB : D.base.SatisfiesBuildingAxiom D.realization)
    {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (i₀ : T₀.toGrp ⟶ G)
    (f₀ : D.base.S ⟶ T₀) (hf₀ : CommGroupScheme.groupHom f₀ ≫ i₀ = D.base.i)
    (hT₀ : IsTorus T₀.toGrp) (hc₀ : IsClosedSubgroup i₀)
    (hGK : IsConnectedReductive G_K)
    (hi₀ : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange b).obj T₀)
      ((GroupScheme.baseChange b).map i₀))
    [Mono ((GroupScheme.baseChange b).map i₀).hom.hom.left]
    (A : KPApartmentData (S := (CommGroupScheme.baseChange b).obj T₀)
      ((GroupScheme.baseChange b).map i₀) (IntegerValuation.order vK))
    (Z : CentralizerDatum (S := (CommGroupScheme.baseChange b).obj T₀)
      ((GroupScheme.baseChange b).map i₀))
    (h6 : IntegerValuation.IsOmegaCompatible vK A Z)
    (hA : KPApartmentData.GaloisStable F 𝕂 i₀ A)
    (H : ReferenceApartmentDescent D.base.toValuationBuildingData
      (buildingData i₀ hGK hi₀ A Z h6) (semilinearData i₀ hGK hi₀ Z h6 hA)) :
    D.HasUnramifiedApartmentComparison (buildingData i₀ hGK hi₀ A Z h6)
      (semilinearData i₀ hGK hi₀ Z h6 hA) H.embedding := by
  rename_i fieldF valF topF localF affine monoI
  let C := buildingData i₀ hGK hi₀ A Z h6
  let Γ := semilinearData i₀ hGK hi₀ Z h6 hA
  intro g
  refine ⟨⟨T₀, i₀ ≫ (G.innerIso g).hom, f₀, hT₀, hc₀.comp_iso _, ?_, ?_⟩, ?_⟩
  · rw [← Category.assoc, hf₀]
  · rw [Functor.map_comp]
    exact hi₀.comp_iso ((GroupScheme.baseChange b).mapIso (G.innerIso g))
  · intro T i f hT
    let j := i ≫ (G.innerIso g⁻¹).hom
    have hf : CommGroupScheme.groupHom f ≫ j = D.base.i := by
      dsimp only [j]
      rw [← Category.assoc, hT.2.2.1, Category.assoc, innerIso_inv_hom,
        Iso.hom_inv_id, Category.comp_id]
    have hj : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange b).obj T) ((GroupScheme.baseChange b).map j) := by
      dsimp only [j]
      rw [Functor.map_comp]
      exact hT.2.2.2.comp_iso ((GroupScheme.baseChange b).mapIso (G.innerIso g⁻¹))
    obtain ⟨k, t, a, ht, hinj, hap, hrange, hlinear, hroots⟩ :=
      @compareSpecialTorus F fieldF valF topF localF G affine D.base.toValuationBuildingData
        ⟨D.realization, hB⟩ T₀ i₀ f₀ hf₀ hGK hi₀ monoI A Z h6 hA H T j f hf hj
    let gK := rationalExtend F 𝕂 G g
    have hcomp : (GroupScheme.baseChange b).map j ≫ ((G_K).innerIso gK).hom = (GroupScheme.baseChange b).map i := by
      have h := congrArg (fun x : T.toGrp ⟶ G => (GroupScheme.baseChange b).map x)
        (show j ≫ (G.innerIso g).hom = i by
          dsimp only [j]
          rw [Category.assoc, innerIso_inv_hom, Iso.inv_hom_id, Category.comp_id])
      rw [Functor.map_comp, baseChange_innerIso_hom, ← rationalExtend_eq_baseChangeBasePoint] at h
      exact h
    have hm (y : C.Apartment) : C.translatedApartmentMap (gK * k) y =
        gK • C.translatedApartmentMap k y := mul_smul _ _ _
    refine ⟨gK * k, t, a, ?_, hinj, ?_, ?_, hlinear, hroots⟩
    · rw [innerIso_mul_hom, ← Category.assoc, ht, Category.assoc, hcomp]
    · intro x
      change H.embedding (g • D.base.apartmentMap x) = C.translatedApartmentMap (gK * k) (a x)
      rw [hm, H.equivariant, hap]
    · have hfixed := @fixedTranslatedApartment_eq F fieldF valF topF localF G affine C Γ g k
      set_option backward.isDefEq.respectTransparency true in
        with_reducible_and_instances exact hrange.trans hfixed

end Langlands.Geometry.Building.UnramifiedBuildingDescent
