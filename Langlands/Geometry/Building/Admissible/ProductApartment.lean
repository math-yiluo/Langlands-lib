import Langlands.Geometry.Building.Admissible.ProductPushforward
import Langlands.Geometry.Building.OmegaCompatibleApartmentUniquenessProof

/-! # The apartment of the second factor of a product -/

set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

open ValuationBuildingData (map_comp_rationalPoints)

variable {k : Type u} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  {T U : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : T.toGrp ⟶ G} {j : U.toGrp ⟶ H}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom (G ⊗ H).X.hom]
  [Smooth G.X.hom] [Smooth H.X.hom] [Smooth (G ⊗ H).X.hom]
  [IsSeparated G.X.hom]
  [Mono j.hom.hom.left] [monoI : Mono (productTorusInclusion (T := T) (U := U) i j).hom.hom.left]
  (hT : IsSplitTorus T.toGrp) (hU : IsSplitTorus U.toGrp)

local notation "P" => CommGroupScheme.prod T U
local notation "p₁" => CommGroupScheme.prodFst T U
local notation "p₂" => CommGroupScheme.prodSnd T U
local notation "I" => productTorusInclusion (T := T) (U := U) (G := G) (H := H) i j

open RootFunctionFamily

section Centralizer

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

include hT hU in
omit monoI in
/-- The full centralizer axiom passes to the second factor. -/
theorem IsCentralizerCompatible.productPushforward (C : CentralizerDatum I)
    (E : CentralizerDatum j) {φ : RootFunctionFamily P (G ⊗ H)}
    (hφ : IsCentralizerCompatible I C.j C.s C.bijective φ) :
    IsCentralizerCompatible j E.j E.s E.bijective (RootFunctionFamily.productPushforward φ) := by
  intro b hb z u hu
  let : Smooth (CommGroupScheme.groupHom p₂).hom.hom.left := smooth_prodSnd hT
  let : Surjective (CommGroupScheme.groupHom p₂).hom.hom.left := surjective_prodSnd
  have hle : SubgroupFunctor.range (C.j ≫ snd G H) ≤ torusCentralizer j := by
    rintro V _ ⟨x, rfl⟩
    change (x ≫ C.j.hom.hom) ≫ (snd G H).hom.hom ∈ (torusCentralizer j).carrier V
    exact TorusCoverTransport.map_mem_torusCentralizer (snd G H) p₂
      (productTorusInclusion_snd (i := i) (j := j)) (by
        rw [← C.isRepresentedBy.2]
        exact ⟨x, rfl⟩)
  let r := E.isRepresentedBy.factorHom (C.j ≫ snd G H) hle
  have hr : r ≫ E.j = C.j ≫ snd G H := E.isRepresentedBy.factorHom_comp _ _
  have hs : C.s ≫ r = CommGroupScheme.groupHom p₂ ≫ E.s := by
    apply E.isRepresentedBy.hom_ext
    rw [Category.assoc, hr, ← Category.assoc, C.comp_eq, Category.assoc, E.comp_eq,
      productTorusInclusion_snd]
  have hz : inrPoints G H (rationalPoints.map E.j z) ∈ centralizerPoints I :=
    map_prodInr_mem_centralizerPoints (map_mem_centralizerPoints E.isRepresentedBy z)
  rw [← torusCentralizer_carrier_base, ← C.isRepresentedBy.2] at hz
  obtain ⟨z', hz'⟩ := SubgroupFunctor.mem_range.mp hz
  change rationalPoints.map C.j z' = inrPoints G H (rationalPoints.map E.j z) at hz'
  have hproj : rationalPoints.map r z' = z := by
    let : Mono E.j.hom.hom := E.isRepresentedBy.1
    apply (cancel_mono E.j.hom.hom).mp
    change rationalPoints.map E.j (rationalPoints.map r z') = rationalPoints.map E.j z
    rw [← MonoidHom.comp_apply (rationalPoints.map E.j) (rationalPoints.map r),
      map_comp_rationalPoints, hr, ← map_comp_rationalPoints C.j (snd G H), MonoidHom.comp_apply,
      hz', map_prodInr_snd]
  have hν := cocharacterMapReal_centralizerTranslation p₂ C.s r E.s hs C.bijective E.bijective z'
  rw [hproj] at hν
  have hev : eval P (p₂ ≫ b) (C.translation z').toAdd = eval U b (E.translation z).toAdd := by
    rw [← hν, eval_cocharacterMapReal]
  have h := hφ (p₂ ≫ b) ((prodSnd_comp_mem_relativeRoots_iff hT hU b).mpr hb) z'
    (inrPoints G H u) ((inrPoints_mem_rootGroupPoints_iff hU hb.1 u).mpr hu)
  simpa only [productPushforward_apply, hz', hev, map_inv, map_mul] using h

end Centralizer

namespace KPApartmentData

variable {ω : kˣ → ℝ}

/-- Project the entire equipollence class to root-function families on the second factor. -/
def productPushforward (D : KPApartmentData I ω) : KPApartmentData j ω where
  carrier := RootFunctionFamily.productPushforward '' D.carrier
  exists_eq_orbit := by
    obtain ⟨φ, hφ, hω, hc⟩ := D.exists_eq_orbit
    refine ⟨RootFunctionFamily.productPushforward φ,
      isRootDatumValuation_productPushforward (i := i) (j := j) hT hU hφ,
      IsSplitTorusCompatible.productPushforward hT hU hω, ?_⟩
    rw [hc]
    ext ψ
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨cocharacterMapReal p₂ v, (productPushforward_vadd φ v).symm⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := cocharacterMapReal_prodSnd_surjective (T := T) (U := U) w
      exact ⟨v +ᵥ φ, ⟨v, rfl⟩, productPushforward_vadd φ v⟩
  smul_mem n ψ hψ := by
    obtain ⟨φ, hφ, rfl⟩ := hψ
    let m := productNormalizerInr (i := i) n
    refine ⟨m • φ, D.smul_mem m _ hφ, ?_⟩
    rw [productPushforward_smul hT, productNormalizerSnd_inr]

/-- Full omega-compatibility descends to the projected apartment class. -/
theorem IsOmegaCompatible.productPushforward [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {C : CentralizerDatum I} {E : CentralizerDatum j}
    {D : KPApartmentData I (localFieldOrder k)} (hD : D.IsOmegaCompatible C) :
    (productPushforward (i := i) (j := j) hT hU D).IsOmegaCompatible E := by
  rintro ψ ⟨φ, hφ, rfl⟩
  exact IsCentralizerCompatible.productPushforward hT hU C E (hD φ hφ)

variable (D : KPApartmentData (S := CommGroupScheme.prod T U) (G := G ⊗ H)
    (productTorusInclusion (T := T) (U := U) i j) ω) (E : KPApartmentData j ω)

include hT hU in
omit [IsSeparated G.X.hom] [Mono j.hom.hom.left] monoI in
private theorem cocharacterMapReal_prodSnd_mem_rootAnnihilator {v : V P}
    (hv : v ∈ rootAnnihilator I) : cocharacterMapReal p₂ v ∈ rootAnnihilator j := by
  rw [mem_rootAnnihilator] at hv ⊢
  intro b hb
  rw [eval_cocharacterMapReal]
  exact hv _ ((prodSnd_comp_mem_relativeRoots_iff hT hU b).mpr hb)

/-- The projection on apartment points is affine, with linear part induced by `p₂`. -/
def productApartmentProjection
    (hE : productPushforward (i := i) (j := j) hT hU D = E) :
    D.Apartment →ᵃ[ℝ] E.Apartment where
  toFun x := ⟨RootFunctionFamily.productPushforward x.val, hE ▸ ⟨x.val, x.mem, rfl⟩⟩
  linear := (rootAnnihilator I).liftQ ((rootAnnihilator j).mkQ ∘ₗ cocharacterMapReal p₂)
    fun _ hv => LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2
      (cocharacterMapReal_prodSnd_mem_rootAnnihilator (i := i) (j := j) hT hU hv))
  map_vadd' x v := Submodule.Quotient.induction_on _ v fun w =>
    Apartment.ext (productPushforward_vadd x.val w)

variable (hE : productPushforward (i := i) (j := j) hT hU D = E)

@[simp] theorem productApartmentProjection_val (x : D.Apartment) :
    (productApartmentProjection (i := i) (j := j) hT hU D E hE x).val = RootFunctionFamily.productPushforward x.val :=
  rfl

/-- The direction map on representatives is the second cocharacter projection. -/
theorem productApartmentProjection_vadd (x : D.Apartment) (v : V P) :
    productApartmentProjection (i := i) (j := j) hT hU D E hE ((Submodule.Quotient.mk v : TranslationSpace I) +ᵥ x) =
      (Submodule.Quotient.mk (cocharacterMapReal p₂ v) : TranslationSpace j) +ᵥ
        productApartmentProjection (i := i) (j := j) hT hU D E hE x :=
  Apartment.ext (productPushforward_vadd x.val v)

/-- The apartment projection is surjective because the target class is the image class. -/
theorem productApartmentProjection_surjective :
    Function.Surjective (productApartmentProjection (i := i) (j := j) hT hU D E hE) := by
  rintro ⟨ψ, hψ⟩
  rw [← hE] at hψ
  obtain ⟨φ, hφ, rfl⟩ := hψ
  exact ⟨⟨φ, hφ⟩, rfl⟩

/-- The apartment projection is equivariant for the projection on normalizers. -/
theorem productApartmentProjection_smul (n : normalizerPoints I) (x : D.Apartment) :
    productApartmentProjection (i := i) (j := j) hT hU D E hE (n • x) =
      productNormalizerSnd hT n • productApartmentProjection (i := i) (j := j) hT hU D E hE x :=
  Apartment.ext (productPushforward_smul hT n x.val)

end KPApartmentData

end Langlands.Geometry.Building
