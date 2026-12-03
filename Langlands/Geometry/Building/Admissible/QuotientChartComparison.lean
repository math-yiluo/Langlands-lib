import Langlands.Geometry.Building.Admissible.Maps
import Langlands.Geometry.Building.FullValidity.Assignment
import Langlands.Geometry.Building.IntegerAffineRootFibreInfinitude
import Langlands.Geometry.Building.IntegerValuationLocalComparison
import Langlands.Geometry.Building.ValuationBuildingDerivedComparison
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.GroupScheme.Rational.TorusNormalizerProof
import Langlands.GroupScheme.Torus.ConnectedCentralizerNormalizer

/-! # Split-torus comparisons for admissible building maps -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped Pointwise CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {B : ValuationBuildingData G} {B' : ValuationBuildingData H} {f : G ⟶ H}

/-- Equivariance and the chart data on the base apartment give reduced admissibility. -/
theorem isAdmissibleMap_of_baseApartment {Φ : B.ReducedBuilding → B'.ReducedBuilding}
    (he : ∀ (g : rationalPoints G) (y : B.ReducedBuilding),
      Φ (g • y) = rationalPoints.map f g • Φ y)
    {h : rationalPoints H} {φ : B.S ⟶ B'.S}
    (hφ : B.i ≫ f = CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h).hom)
    {a : B.Apartment → B'.Apartment}
    (ha : ∀ x, Φ (B.apartmentMap x) = B'.translatedApartmentMap h (a x))
    (hlin : ∀ (v : V B.S) (x : B.Apartment),
      a ((Submodule.Quotient.mk v : TranslationSpace B.i) +ᵥ x) =
        (Submodule.Quotient.mk (cocharacterMapReal φ v) : TranslationSpace B'.i) +ᵥ a x) :
    IsAdmissibleMap B B' f Φ where
  map_smul := he
  apartment g := by
    refine ⟨rationalPoints.map f g * h, φ, ?_, a, fun x => ?_, hlin⟩
    · rw [IsChartTorusMap, innerIso_hom_comp f g, ← Category.assoc B.i f,
        hφ, innerIso_mul_hom]
      simp only [Category.assoc]
      rfl
    · rw [translatedApartmentMap, he, ha, ← translatedApartmentMap_mul]

/-- A split torus whose rational points normalize a maximal split torus factors through the
latter. Density gives the scheme-level normalizer containment. Connectedness then gives
centralizer containment, and maximality gives the factorization. -/
private theorem exists_torusFactor_of_normalizerPoints
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsSplitTorus T.toGrp)
    (j : T.toGrp ⟶ H) (hn : ∀ s : rationalPoints T.toGrp,
      rationalPoints.map j s ∈ normalizerPoints B'.i) :
    ∃ φ : T ⟶ B'.S, CommGroupScheme.groupHom φ ≫ B'.i = j := by
  let : Smooth T.X.hom := hT.smooth
  let : IsAffineHom T.X.hom := hT.isAffineHom
  let : ConnectedSpace T.X.left := hT.connectedSpace
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
  obtain ⟨N, n, hnc, _, hrep⟩ := (torusNormalizerRepresentable F H B'.isConnectedReductive
    B'.S B'.i B'.isMaximalSplitTorus.1).1
  have hr : SubgroupFunctor.range j ≤ torusNormalizer B'.i := by
    rw [← hrep.2]
    apply SubgroupFunctor.range_le_of_localField_points hnc
    rintro _ ⟨s, rfl⟩
    rw [hrep.2]
    exact normalizerPoints_le_torusNormalizer B'.i (hn s)
  have hc : SubgroupFunctor.range j ≤ torusCentralizer B'.i :=
    range_le_torusCentralizer_of_connected_normalizer_splitTorus B'.i B'.isMaximalSplitTorus.1.1
      (SubgroupFunctor.range B'.i) (le_refl _) (by
        rintro U _ ⟨s, rfl⟩ V a t
        change U ⟶ B'.S.X at s
        change Commute (a ≫ s ≫ B'.i.hom.hom) (t ≫ B'.i.hom.hom)
        have hst := (Commute.all (a ≫ s) t).map
          ((yonedaGrp.map B'.i).app (Opposite.op V)).hom
        change Commute ((a ≫ s) ≫ B'.i.hom.hom) (t ≫ B'.i.hom.hom) at hst
        simpa only [Category.assoc] using hst) j hr
  obtain ⟨p, hp⟩ := B'.isMaximalSplitTorus.exists_factor_of_commute hT j (fun U x y => by
    simpa only [Category.id_comp] using hc U (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩) U (𝟙 U) y)
  exact ⟨Additive.ofMul p, hp⟩

/-- The rational points of the chart torus preserve its base apartment. -/
theorem torusPoint_smul_apartment (B : ValuationBuildingData G)
    (s : rationalPoints B.S.toGrp) :
    rationalPoints.map B.i s • B.apartmentImage = B.apartmentImage := by
  apply MulAction.mem_stabilizer_iff.mp
  apply B.normalizerPoints_le_stabilizer_apartmentImage
  have hs : rationalPoints.map B.i s =
      rationalPoints.map B.centralizer.j (rationalPoints.map B.centralizer.s s) := by
    rw [← MonoidHom.comp_apply, map_comp_rationalPoints, B.centralizer.comp_eq]
  rw [hs]
  exact centralizerPoints_le_normalizerPoints B.i
    (map_mem_centralizerPoints B.centralizer.isRepresentedBy _)

/-- The conjugate chart torus preserves the translated apartment. -/
theorem torusPoint_smul_translatedApartment (B : ValuationBuildingData G)
    (h : rationalPoints G) (s : rationalPoints B.S.toGrp) :
    rationalPoints.map (B.i ≫ (G.innerIso h).hom) s • (h • B.apartmentImage) =
      h • B.apartmentImage := by
  rw [← map_comp_rationalPoints, MonoidHom.comp_apply, rationalPoints_map_innerIso]
  change (h * rationalPoints.map B.i s * h⁻¹) • (h • B.apartmentImage) = _
  rw [mul_smul, inv_smul_smul, mul_smul, torusPoint_smul_apartment]

/-- Among the apartments of the building, the base apartment is the only one preserved by
all rational points of its maximal split torus. -/
theorem IsApartment.eq_apartmentImage_of_torus_stable {Y : Set B.ReducedBuilding}
    (hY : B.IsApartment Y) (hN : B.HasNormalizerApartmentStabilizer)
    (hs : ∀ s : rationalPoints B.S.toGrp, rationalPoints.map B.i s • Y = Y) :
    Y = B.apartmentImage := by
  obtain ⟨h, rfl⟩ := hY
  let j := B.i ≫ (G.innerIso h⁻¹).hom
  have hn : ∀ s : rationalPoints B.S.toGrp, rationalPoints.map j s ∈ normalizerPoints B.i := by
    intro s
    apply (hN.smul_apartmentImage_eq_iff B _).1
    dsimp only [j]
    rw [← map_comp_rationalPoints, MonoidHom.comp_apply, rationalPoints_map_innerIso]
    change (h⁻¹ * rationalPoints.map B.i s * (h⁻¹)⁻¹) • B.apartmentImage = _
    rw [inv_inv, mul_smul, mul_smul, hs, inv_smul_smul]
  obtain ⟨φ, hφ⟩ := exists_torusFactor_of_normalizerPoints B.isMaximalSplitTorus.1.1 j hn
  let : IsIso (CommGroupScheme.groupHom φ) :=
    (B.isMaximalSplitTorus.comp_iso (G.innerIso h⁻¹)).2
      B.S B.i B.isMaximalSplitTorus.1 (CommGroupScheme.groupHom φ) hφ
  have hh : h⁻¹ ∈ normalizerPoints B.i :=
    ⟨CommGroupScheme.isoOfGroupIso (asIso (CommGroupScheme.groupHom φ)), hφ.symm⟩
  exact (hN.smul_apartmentImage_eq_iff B h).2 (by simpa only [inv_inv] using inv_mem hh)

/-- A map that intertwines two group elements commutes with their actions on image sets. -/
theorem image_smul_of_map_smul
    {Φ : B.ReducedBuilding → B'.ReducedBuilding}
    {g : rationalPoints G} {h : rationalPoints H} {Y : Set B.ReducedBuilding}
    (he : ∀ y, Φ (g • y) = h • Φ y) :
    Φ '' (g • Y) = h • (Φ '' Y) :=
  Set.image_comm he

/-- A surjective chart identifies the image of the whole source apartment. -/
theorem image_apartment_of_surjective_chart
    {Φ : B.ReducedBuilding → B'.ReducedBuilding}
    {g : rationalPoints G} {h : rationalPoints H}
    {a : B.Apartment → B'.Apartment} (has : Function.Surjective a)
    (ha : ∀ x, Φ (B.translatedApartmentMap g x) = B'.translatedApartmentMap h (a x)) :
    Φ '' (g • B.apartmentImage) = h • B'.apartmentImage := by
  rw [← range_translatedApartmentMap, ← range_translatedApartmentMap]
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨a x, (ha x).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := has x
    exact ⟨_, ⟨y, rfl⟩, ha y⟩

/-- A surjective apartment chart of an equivariant map supplies a map of chart tori. -/
theorem exists_chartTorusMap_of_surjective
    {Φ : B.ReducedBuilding → B'.ReducedBuilding}
    (he : ∀ (g : rationalPoints G) (y : B.ReducedBuilding),
      Φ (g • y) = rationalPoints.map f g • Φ y)
    (hN : B'.HasNormalizerApartmentStabilizer) {h : rationalPoints H}
    (a : B.Apartment → B'.Apartment) (ha_surj : Function.Surjective a)
    (ha : ∀ x, Φ (B.apartmentMap x) = B'.translatedApartmentMap h (a x)) :
    ∃ φ : B.S ⟶ B'.S, B.i ≫ f = CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h).hom := by
  have hImage : Φ '' B.apartmentImage = h • B'.apartmentImage := by
    simpa only [one_smul] using image_apartment_of_surjective_chart (g := 1) ha_surj
      (fun x => by simpa only [translatedApartmentMap_one] using ha x)
  let j := B.i ≫ f ≫ (H.innerIso h⁻¹).hom
  have hn : ∀ s : rationalPoints B.S.toGrp,
      rationalPoints.map j s ∈ normalizerPoints B'.i := by
    intro s
    apply (hN.smul_apartmentImage_eq_iff B' _).1
    have hs : rationalPoints.map f (rationalPoints.map B.i s) • (Φ '' B.apartmentImage) =
        Φ '' B.apartmentImage := by
      rw [← image_smul_of_map_smul (B := B) (B' := B') (he (rationalPoints.map B.i s)),
        torusPoint_smul_apartment]
    rw [hImage] at hs
    dsimp only [j]
    rw [← map_comp_rationalPoints, ← map_comp_rationalPoints, MonoidHom.comp_apply,
      MonoidHom.comp_apply, rationalPoints_map_innerIso]
    change (h⁻¹ * rationalPoints.map f (rationalPoints.map B.i s) * (h⁻¹)⁻¹) •
      B'.apartmentImage = _
    rw [inv_inv, mul_smul, mul_smul, hs, inv_smul_smul]
  obtain ⟨φ, hφ⟩ := exists_torusFactor_of_normalizerPoints B.isMaximalSplitTorus.1.1 j hn
  refine ⟨φ, ?_⟩
  rw [← Category.assoc, hφ]
  dsimp only [j]
  rw [H.innerIso_inv_hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

private theorem cocharacterPoint_smul_apartment (B : ValuationBuildingData G)
    (c : cocharacterLattice B.S) (x : B.Apartment) :
    rationalPoints.map B.i
        (CocharacterUniformizer.cocharacterPoints F B.S c
          (SplitTorusValuation.uniformizerUnit F)) • B.apartmentMap x =
      B.apartmentMap ((Submodule.Quotient.mk ((-1 : ℝ) ⊗ₜ[ℤ] c) :
        TranslationSpace B.i) +ᵥ x) := by
  let t := SplitTorusValuation.uniformizerUnit F
  let z := (IntegerValuationBuildingData.ofLocal B).cocharacterCentralizerPoint c t
  have hz : rationalPoints.map B.centralizer.j z =
      rationalPoints.map B.i (CocharacterUniformizer.cocharacterPoints F B.S c t) := by
    change rationalPoints.map B.centralizer.j
      (rationalPoints.map B.centralizer.s _) = _
    rw [← MonoidHom.comp_apply, map_comp_rationalPoints, B.centralizer.comp_eq]
  have h := (IntegerValuationBuildingData.ofLocal B).translation_cocharacterCentralizerPoint c t
  have ht : localFieldOrder F t = 1 := by
    simp [t, localFieldOrder, SplitTorusValuation.fieldOrderUnits_uniformizerUnit]
  rw [IntegerValuationBuildingData.ofLocal_translation, IntegerValuation.order_normalized, ht] at h
  change (B.translation z).toAdd = (-1 : ℝ) ⊗ₜ[ℤ] c at h
  simpa only [hz, h] using B.centralizer_smul_apartmentMap z x

/-- In an affine chart of an equivariant map, the linear part is determined by the map of
the chart tori. Integral cocharacters evaluated at a uniformizer supply the translations
that determine this linear part. -/
theorem affine_chart_map_vadd_of_equivariant
    {Φ : B.ReducedBuilding → B'.ReducedBuilding}
    (he : ∀ (g : rationalPoints G) (y : B.ReducedBuilding),
      Φ (g • y) = rationalPoints.map f g • Φ y)
    (hB' : Function.Injective B'.apartmentMap) {h : rationalPoints H}
    {φ : B.S ⟶ B'.S}
    (hφ : B.i ≫ f = CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h).hom)
    (a : B.Apartment →ᵃ[ℝ] B'.Apartment)
    (ha : ∀ x, Φ (B.apartmentMap x) = B'.translatedApartmentMap h (a x))
    (v : V B.S) (x : B.Apartment) :
    a ((Submodule.Quotient.mk v : TranslationSpace B.i) +ᵥ x) =
      (Submodule.Quotient.mk (cocharacterMapReal φ v) : TranslationSpace B'.i) +ᵥ a x := by
  have hgen : ∀ c : cocharacterLattice B.S,
      (a.linear ∘ₗ (rootAnnihilator B.i).mkQ) ((-1 : ℝ) ⊗ₜ[ℤ] c) =
        ((rootAnnihilator B'.i).mkQ ∘ₗ cocharacterMapReal φ) ((-1 : ℝ) ⊗ₜ[ℤ] c) := by
    intro c
    let t := SplitTorusValuation.uniformizerUnit F
    let s := CocharacterUniformizer.cocharacterPoints F B.S c t
    let s' := CocharacterUniformizer.cocharacterPoints F B'.S (c ≫ φ) t
    have hs : rationalPoints.map f (rationalPoints.map B.i s) =
        h * rationalPoints.map B'.i s' * h⁻¹ := by
      have hmap : rationalPoints.map (CommGroupScheme.groupHom φ) s = s' := by
        change ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))).symm t ≫
          (CommGroupScheme.groupHom c).hom.hom) ≫ (CommGroupScheme.groupHom φ).hom.hom = _
        rw [← comp_groupHom_comp]
        rfl
      rw [← MonoidHom.comp_apply, map_comp_rationalPoints, hφ,
        ← map_comp_rationalPoints, ← map_comp_rationalPoints,
        MonoidHom.comp_apply, MonoidHom.comp_apply, hmap, rationalPoints_map_innerIso]
      rfl
    have hstep := he (rationalPoints.map B.i s) (B.apartmentMap x)
    rw [show rationalPoints.map B.i s • B.apartmentMap x = _ from
      cocharacterPoint_smul_apartment B c x, ha, ha, hs] at hstep
    simp only [translatedApartmentMap, mul_smul, inv_smul_smul] at hstep
    rw [show rationalPoints.map B'.i s' • B'.apartmentMap (a x) = _ from
      cocharacterPoint_smul_apartment B' (c ≫ φ) (a x)] at hstep
    have hx := B'.translatedApartmentMap_injective hB' h hstep
    rw [AffineMap.map_vadd] at hx
    change a.linear ((rootAnnihilator B.i).mkQ ((-1 : ℝ) ⊗ₜ[ℤ] c)) +ᵥ a x = _ at hx
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cocharacterMapReal_tmul]
    exact vadd_right_cancel (a x) hx
  have hL : ∀ v : V B.S, (a.linear ∘ₗ (rootAnnihilator B.i).mkQ) v =
      ((rootAnnihilator B'.i).mkQ ∘ₗ cocharacterMapReal φ) v := by
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul r c =>
      have hr : r ⊗ₜ[ℤ] c = (-r) • ((-1 : ℝ) ⊗ₜ[ℤ] c) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, neg_mul_neg, mul_one]
      rw [hr, map_smul, map_smul, hgen c]
    | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  rw [AffineMap.map_vadd]
  exact congrArg (· +ᵥ a x) (hL v)

/-- Equivariant building isomorphisms along a group homomorphism are admissible when the
target apartment embeddings and normalizer stabilizers satisfy the building axioms. -/
theorem IsEquivariantBuildingIso.isAdmissibleMap
    {Φ : B.ReducedBuilding ≃ B'.ReducedBuilding}
    (hΦ : IsEquivariantBuildingIso B B' (rationalPoints.map f) Φ)
    (hN : B'.HasNormalizerApartmentStabilizer)
    (hB' : Function.Injective B'.apartmentMap) :
    IsAdmissibleMap B B' f Φ := by
  obtain ⟨h, a, ha⟩ := hΦ.1.exists_affineEquiv 1
  simp only [translatedApartmentMap_one] at ha
  obtain ⟨φ, hφ⟩ := exists_chartTorusMap_of_surjective hΦ.2 hN a a.surjective ha
  exact isAdmissibleMap_of_baseApartment hΦ.2 hφ ha
    (affine_chart_map_vadd_of_equivariant hΦ.2 hB' hφ a.toAffineMap ha)

/-- The inverse building isomorphism intertwines the action of each point with that of
its image under the group map. -/
theorem IsEquivariantBuildingIso.symm_map_smul
    {Φ : B.ReducedBuilding ≃ B'.ReducedBuilding} {p : rationalPoints G →* rationalPoints H}
    (hΦ : IsEquivariantBuildingIso B B' p Φ) (g : rationalPoints G) (y : B'.ReducedBuilding) :
    Φ.symm (p g • y) = g • Φ.symm y := by
  apply Φ.injective
  rw [Equiv.apply_symm_apply, hΦ.2, Equiv.apply_symm_apply]

/-- The translation law of an admissible map gives affine maps on its apartment charts. -/
theorem IsAdmissibleMap.exists_affineMap_and_torusMap
    {Φ : B.ReducedBuilding → B'.ReducedBuilding} (hΦ : IsAdmissibleMap B B' f Φ)
    (g : rationalPoints G) :
    ∃ (h : rationalPoints H) (φ : B.S ⟶ B'.S),
      IsChartTorusMap B B' f g h φ ∧ ∃ a : B.Apartment →ᵃ[ℝ] B'.Apartment,
        ∀ x, Φ (B.translatedApartmentMap g x) = B'.translatedApartmentMap h (a x) := by
  obtain ⟨h, φ, hφ, a, ha, hlin⟩ := hΦ.apartment g
  have hker : rootAnnihilator B.i ≤
      LinearMap.ker ((rootAnnihilator B'.i).mkQ ∘ₗ cocharacterMapReal φ) := by
    intro v hv
    obtain ⟨x⟩ := (inferInstance : Nonempty B.Apartment)
    have hv₀ := (Submodule.Quotient.mk_eq_zero (rootAnnihilator B.i)).2 hv
    have hx := hlin v x
    rw [hv₀, zero_vadd] at hx
    exact LinearMap.mem_ker.2 (vadd_right_cancel (a x)
      ((zero_vadd (TranslationSpace B'.i) (a x)).trans hx)).symm
  let b : B.Apartment →ᵃ[ℝ] B'.Apartment :=
    { toFun := a
      linear := (rootAnnihilator B.i).liftQ _ hker
      map_vadd' x v := Submodule.Quotient.induction_on _ v (fun w => hlin w x) }
  exact ⟨h, φ, hφ, b, ha⟩

/-- An isomorphism has an affine equivalence in any pair of charts of matching
apartments. -/
theorem IsBuildingIso.exists_affineEquiv_of_image
    {Φ : B.ReducedBuilding ≃ B'.ReducedBuilding} (hΦ : IsBuildingIso B B' Φ)
    (hN : B'.HasNormalizerApartmentStabilizer) {g : rationalPoints G} {h : rationalPoints H}
    (hImage : Φ '' (g • B.apartmentImage) = h • B'.apartmentImage) :
    ∃ a : B.Apartment ≃ᵃ[ℝ] B'.Apartment,
      ∀ x, Φ (B.translatedApartmentMap g x) = B'.translatedApartmentMap h (a x) := by
  obtain ⟨h', a, ha⟩ := hΦ.exists_affineEquiv g
  have heq := (image_apartment_of_surjective_chart a.surjective ha).symm.trans hImage
  let hh := (B'.smul_apartmentImage_eq_iff hN h' h).1 heq
  refine ⟨a.trans (B'.apartmentChartTransition h' h hh), fun x => ?_⟩
  rw [AffineEquiv.trans_apply, B'.translatedApartmentMap_transition, ha]

/-- The inverse of a building isomorphism has affine charts on all apartments. -/
theorem IsBuildingIso.exists_symm_affineEquiv
    {Φ : B.ReducedBuilding ≃ B'.ReducedBuilding} (hΦ : IsBuildingIso B B' Φ)
    (hN : B'.HasNormalizerApartmentStabilizer) (h : rationalPoints H) :
    ∃ (g : rationalPoints G) (a : B'.Apartment ≃ᵃ[ℝ] B.Apartment),
      ∀ x, Φ.symm (B'.translatedApartmentMap h x) = B.translatedApartmentMap g (a x) := by
  have hImage := Φ.image_symm_image (h • B'.apartmentImage)
  have hY : B.IsApartment (Φ.symm '' (h • B'.apartmentImage)) := by
    apply (hΦ.isApartment_image_iff _).1
    rw [hImage]
    exact ⟨h, rfl⟩
  obtain ⟨g, hg⟩ := hY
  rw [hg] at hImage
  obtain ⟨a, ha⟩ := hΦ.exists_affineEquiv_of_image hN hImage
  refine ⟨g, a.symm, fun x => Φ.injective ?_⟩
  rw [Equiv.apply_symm_apply, ha, AffineEquiv.apply_symm_apply]

/-- Each apartment is mapped onto a translated apartment by an affine map. -/
def HasSurjectiveAffineCharts (B : ValuationBuildingData G) (B' : ValuationBuildingData H)
    (Φ : B.ReducedBuilding → B'.ReducedBuilding) : Prop :=
  ∀ g : rationalPoints G, ∃ (h : rationalPoints H) (a : B.Apartment →ᵃ[ℝ] B'.Apartment),
    Function.Surjective a ∧
      ∀ x, Φ (B.translatedApartmentMap g x) = B'.translatedApartmentMap h (a x)

theorem IsBuildingIso.hasSurjectiveAffineCharts
    {Φ : B.ReducedBuilding ≃ B'.ReducedBuilding} (hΦ : IsBuildingIso B B' Φ) :
    HasSurjectiveAffineCharts B B' Φ := by
  intro g
  obtain ⟨h, a, ha⟩ := hΦ.exists_affineEquiv g
  exact ⟨h, a.toAffineMap, a.surjective, ha⟩

theorem IsBuildingIso.hasSurjectiveAffineCharts_symm
    {Φ : B.ReducedBuilding ≃ B'.ReducedBuilding} (hΦ : IsBuildingIso B B' Φ)
    (hN : B'.HasNormalizerApartmentStabilizer) :
    HasSurjectiveAffineCharts B' B Φ.symm := by
  intro h
  obtain ⟨g, a, ha⟩ := hΦ.exists_symm_affineEquiv hN h
  exact ⟨g, a.toAffineMap, a.surjective, ha⟩

theorem HasSurjectiveAffineCharts.comp
    {J : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom J.X.hom]
    {B'' : ValuationBuildingData J}
    {Φ : B.ReducedBuilding → B'.ReducedBuilding} {Ψ : B'.ReducedBuilding → B''.ReducedBuilding}
    (hΨ : HasSurjectiveAffineCharts B' B'' Ψ) (hΦ : HasSurjectiveAffineCharts B B' Φ) :
    HasSurjectiveAffineCharts B B'' (Ψ ∘ Φ) := by
  intro g
  obtain ⟨h, a, has, ha⟩ := hΦ g
  obtain ⟨k, b, hbs, hb⟩ := hΨ h
  refine ⟨k, b.comp a, hbs.comp has, fun x => ?_⟩
  exact (congrArg Ψ (ha x)).trans (hb (a x))

theorem HasSurjectiveAffineCharts.smul_comp_smul
    {Φ : B.ReducedBuilding → B'.ReducedBuilding}
    (hΦ : HasSurjectiveAffineCharts B B' Φ) (g : rationalPoints G) (h : rationalPoints H) :
    HasSurjectiveAffineCharts B B' (fun y => h • Φ (g • y)) := by
  intro k
  obtain ⟨l, a, has, ha⟩ := hΦ (g * k)
  refine ⟨h * l, a, has, fun x => ?_⟩
  change h • Φ (g • B.translatedApartmentMap k x) = _
  rw [← B.translatedApartmentMap_mul, ha, B'.translatedApartmentMap_mul]

end Langlands.Geometry.Building.ValuationBuildingData
