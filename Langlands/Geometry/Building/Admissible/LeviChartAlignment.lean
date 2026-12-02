import Langlands.Geometry.Building.Admissible.LeviApartmentComparison
import Langlands.GroupScheme.Rational.GenericMinimalParabolicReduction

/-! # Chart alignment when an admissible map carries maximal split tori onto maximal split tori -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Plancherel

namespace Langlands.Geometry.Building.ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {B : ValuationBuildingData G} {C : ValuationBuildingData H} {f : G ⟶ H}

/-- A chart torus map is invertible when the source base torus maps to a maximal split torus. -/
theorem IsChartTorusMap.isIso {g : rationalPoints G} {h : rationalPoints H} {t : B.S ⟶ C.S}
    (ht : IsChartTorusMap B C f g h t) (hf : IsMaximalSplitTorus (B.i ≫ f)) : IsIso t := by
  have hmax := hf.comp_iso (H.innerIso (rationalPoints.map f g))
  rw [Category.assoc, rationalPoints.map_apply, ← innerIso_hom_comp_groupHom f g] at hmax
  have hg := C.isMaximalSplitTorus.comp_iso (H.innerIso h)
  have : IsIso (CommGroupScheme.groupHom t) := hmax.2 C.S _ hg.1 _ ht.symm
  exact CommGroupScheme.isIso_of_groupHom_isIso t

/-- Every enlarged point is in a translated enlarged base apartment. -/
theorem exists_enlargedTranslatedApartmentMap (B : ValuationBuildingData G)
    (z : B.EnlargedBuilding) :
    ∃ (g : rationalPoints G) (x : B.EnlargedApartment), B.enlargedTranslatedApartmentMap g x = z := by
  obtain ⟨g, x, hx⟩ := B.exists_smul_apartmentMap z.1
  exact ⟨g, (x, g⁻¹ • z.2), Prod.ext hx (smul_inv_smul _ _)⟩

private theorem chart_bijective {t : B.S ⟶ C.S} [IsIso t]
    (hB : Function.Surjective B.enlargedTranslation) (hC : Function.Bijective C.enlargedTranslation)
    (a : B.EnlargedApartment → C.EnlargedApartment)
    (ha : ∀ v x, a (B.enlargedTranslation v +ᵥ x) =
      C.enlargedTranslation (cocharacterMapReal t v) +ᵥ a x) : Function.Bijective a := by
  have ht : Function.Bijective (cocharacterMapReal t) := (cocharacterRealCongr (asIso t)).bijective
  constructor
  · intro x y he
    obtain ⟨v, hv⟩ := hB (x -ᵥ y)
    have hxy : B.enlargedTranslation v +ᵥ y = x := by rw [hv, vsub_vadd]
    have hz : C.enlargedTranslation (cocharacterMapReal t v) = 0 := by
      have hh := ha v y
      rw [hxy, he] at hh
      calc
        C.enlargedTranslation (cocharacterMapReal t v) =
            (C.enlargedTranslation (cocharacterMapReal t v) +ᵥ a y) -ᵥ a y :=
          (vadd_vsub _ _).symm
        _ = 0 := by rw [← hh, vsub_self]
    have hv₀ : v = 0 := by
      apply ht.1
      apply hC.1
      simpa only [map_zero] using hz
    rw [hv₀, map_zero, zero_vadd] at hxy
    exact hxy.symm
  · intro y
    obtain ⟨x⟩ := (inferInstance : Nonempty B.EnlargedApartment)
    obtain ⟨v, hv⟩ := hC.2 (y -ᵥ a x)
    obtain ⟨w, hw⟩ := ht.2 v
    exact ⟨B.enlargedTranslation w +ᵥ x, by rw [ha, hw, hv, vsub_vadd]⟩

/-- For a fixed source chart, any description of its maximal split torus in the target can be
used as the target chart, and the coordinate map in those charts is bijective. -/
theorem IsAdmissibleEnlargedMap.exists_chartEquiv {ψ : B.EnlargedBuilding → C.EnlargedBuilding}
    (hψ : IsAdmissibleEnlargedMap B C f ψ) (hf : IsMaximalSplitTorus (B.i ≫ f))
    (hB : Function.Surjective B.enlargedTranslation) (hC : Function.Bijective C.enlargedTranslation)
    {g : rationalPoints G} {h : rationalPoints H} {t : B.S ⟶ C.S}
    (ht : IsChartTorusMap B C f g h t) :
    ∃ a : B.EnlargedApartment ≃ C.EnlargedApartment,
      (∀ x, ψ (B.enlargedTranslatedApartmentMap g x) = C.enlargedTranslatedApartmentMap h (a x)) ∧
      ∀ v x, a (B.enlargedTranslation v +ᵥ x) =
        C.enlargedTranslation (cocharacterMapReal t v) +ᵥ a x := by
  obtain ⟨h₀, t₀, ht₀, a, ha, hv⟩ := hψ.apartment g
  let := ht₀.isIso hf
  let := ht.isIso hf
  let σ := (asIso t₀).symm ≪≫ asIso t
  have he : CommGroupScheme.groupHom t₀ ≫ C.i ≫ (H.innerIso h₀).hom =
      CommGroupScheme.groupHom t ≫ C.i ≫ (H.innerIso h).hom := ht₀.symm.trans ht
  have hn : IsNormalizingPoint C.i (h⁻¹ * h₀) σ := by
    rw [IsNormalizingPoint, innerIso_mul_hom, innerIso_inv_hom, ← Category.assoc, Iso.comp_inv_eq]
    have hh := (Iso.eq_inv_comp (DatumTransport.torusGrpIso (asIso t₀))).2 he
    change (C.i ≫ (H.innerIso h₀).hom) =
      (CommGroupScheme.groupHom (asIso t₀).inv ≫ CommGroupScheme.groupHom t) ≫
        C.i ≫ (H.innerIso h).hom
    simpa only [DatumTransport.torusGrpIso_inv, Category.assoc] using hh
  let n : normalizerPoints C.i := ⟨h⁻¹ * h₀, ⟨σ, hn⟩⟩
  have hs : h * (n : rationalPoints H) = h₀ := by simp [n]
  have hσ := (isNormalizingPoint_normalizingAut C.i n).unique C.i hn
  let b : B.EnlargedApartment → C.EnlargedApartment := fun x => n • a x
  have hb (x : B.EnlargedApartment) : ψ (B.enlargedTranslatedApartmentMap g x) =
      C.enlargedTranslatedApartmentMap h (b x) := by
    rw [ha]
    change h₀ • C.enlargedApartmentMap (a x) = h • C.enlargedApartmentMap (n • a x)
    rw [← C.normalizer_smul_enlargedApartmentMap, ← mul_smul, hs]
  have hw (v : V B.S) (x : B.EnlargedApartment) :
      b (B.enlargedTranslation v +ᵥ x) = C.enlargedTranslation (cocharacterMapReal t v) +ᵥ b x := by
    dsimp only [b]
    rw [hv, C.normalizer_smul_enlarged_vadd]
    have hco : RealTorusSpace.normalizerAction C.i n (cocharacterMapReal t₀ v) =
        cocharacterMapReal t v := by
      change cocharacterRealAut (normalizingAut C.i n) (cocharacterMapReal t₀ v) = _
      rw [hσ]
      change cocharacterMapReal σ.hom (cocharacterMapReal t₀ v) = _
      rw [← LinearMap.comp_apply, ← cocharacterMapReal_comp]
      change cocharacterMapReal ((asIso t₀).hom ≫ (asIso t₀).inv ≫ t) v = _
      rw [Iso.hom_inv_id_assoc]
    rw [hco]
  exact ⟨Equiv.ofBijective b (chart_bijective hB hC b hw), hb, hw⟩

/-- A maximal-rank map is injective when each pair of source points has a common apartment
and the target apartment chart is injective. -/
theorem IsAdmissibleEnlargedMap.injective_of_isMaximalSplitTorus
    {ψ : B.EnlargedBuilding → C.EnlargedBuilding} (hψ : IsAdmissibleEnlargedMap B C f ψ)
    (hf : IsMaximalSplitTorus (B.i ≫ f)) (hB : Function.Surjective B.enlargedTranslation)
    (hC : Function.Bijective C.enlargedTranslation) (hCinj : Function.Injective C.apartmentMap)
    (hcommon : ∀ x : B.ReducedBuilding, B.HasCommonApartmentWith x) : Function.Injective ψ := by
  intro x y he
  obtain ⟨_, ⟨g, rfl⟩, hx, hy⟩ := hcommon x.1 y.1
  have hmem (z : B.EnlargedBuilding) (hz : z.1 ∈ g • B.apartmentImage) :
      z ∈ Set.range (B.enlargedTranslatedApartmentMap g) := by
    rw [B.range_enlargedTranslatedApartmentMap, B.enlargedTranslatedApartment_eq_prod]
    exact ⟨hz, Set.mem_univ _⟩
  obtain ⟨x', rfl⟩ := hmem x hx
  obtain ⟨y', rfl⟩ := hmem y hy
  obtain ⟨h, t, ht, _⟩ := hψ.apartment g
  obtain ⟨a, ha, _⟩ := hψ.exists_chartEquiv hf hB hC ht
  rw [ha x', ha y'] at he
  have he' := C.enlargedApartmentMap_injective hCinj
    ((MulAction.injective h) he)
  rw [a.injective he']

end Langlands.Geometry.Building.ValuationBuildingData
