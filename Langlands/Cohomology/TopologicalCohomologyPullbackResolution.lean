import Langlands.Cohomology.TopologicalCohomologyPullback
import Langlands.Cohomology.DerivedPlusExactSourceResolution
import Langlands.Cohomology.AcyclicResolution.ExactComparison

/-! # Pullback on topological cohomology computed by right resolutions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Cohomology.TopologicalDerivedSections

open Langlands.Cohomology.DerivedPlusExactSource Langlands.Cohomology.AcyclicResolution

attribute [local instance] HasDerivedCategory.standard

variable {X Y : TopCat.{u}} (R : Type u) [CommRing R]

local notation "Γ₀" T:max => Langlands.Sheaf.CompactSupport.globalSections (X := T) (R := R)
set_option hygiene false in
local notation "invImage" f:max => TopCat.Sheaf.pullback (ModuleCat.{u} R) f
set_option hygiene false in
local notation "dirImage" f:max => TopCat.Sheaf.pushforward (ModuleCat.{u} R) f
set_option hygiene false in
local notation "imageAdj" f:max => TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f

/-- In each degree, pullback on ordinary cohomology, read on an injective resolution `J` of the
coefficients, is the homology of the termwise section pullback on `J` followed by the
comparison map of any augmentation-compatible lift of the inverse image of `J` to an injective
resolution `I'` of the inverse-image coefficients. -/
@[reassoc]
theorem cohomologyPullback_resolutionLift (f : X ⟶ Y) {A : ModuleSheaf Y R}
    (J : InjectiveResolution A) (I' : InjectiveResolution ((invImage f).obj A))
    (lam : ((invImage f).mapHomologicalComplex _).obj J.cocomplex ⟶ I'.cocomplex)
    (hlam : mapResolutionAugmentation (invImage f) J.ι ≫ lam = I'.ι) (q : ℕ) :
    (J.isoRightDerivedObj (Γ₀ Y) q).inv ≫ (cohomologyPullback R f q).app A =
      HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (sectionsPullback R f) _).app J.cocomplex) q ≫
        comparison (Γ₀ X) I' lam q := by
  have e : (cohomologyPullback R f q).app A =
      (DerivedPlus.homologyNatIso (Γ₀ Y) q).inv.app A ≫
        (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) (q : ℤ)).map
          ((derivedComplexComparison (invImage f) (Γ₀ Y) (Γ₀ X) (sectionsPullback R f)).app A) ≫
        (DerivedPlus.homologyNatIso (Γ₀ X) q).hom.app ((invImage f).obj A) := rfl
  rw [e]
  exact homology_derivedComplexComparison_resolutionLift (invImage f) (Γ₀ Y) (Γ₀ X)
    (sectionsPullback R f) J I' lam hlam q

variable (f : X ⟶ Y) {A : ModuleSheaf Y R} {B : ModuleSheaf X R}
  {K : CochainComplex (ModuleSheaf Y R) ℕ} {M : CochainComplex (ModuleSheaf X R) ℕ}
  (εA : (CochainComplex.single₀ _).obj A ⟶ K) [QuasiIso εA]
  (εB : (CochainComplex.single₀ _).obj B ⟶ M) [QuasiIso εB]

/-- Pullback with an inverse-image coefficient map, read through right resolutions: if `k`
is a cochain map from the inverse image of the resolution `εA` to the resolution `εB` lying
over the coefficient map `b`, then the comparison map of `εA` followed by the pullback is the
homology of the termwise section pullback followed by global sections of `k`, then the
comparison map of `εB`. -/
theorem resolutionComparison_cohomologyPullbackMap (b : (invImage f).obj A ⟶ B)
    (k : ((invImage f).mapHomologicalComplex _).obj K ⟶ M)
    (hk : mapResolutionAugmentation (invImage f) εA ≫ k =
      (CochainComplex.single₀ _).map b ≫ εB) (q : ℕ) :
    resolutionComparison (Γ₀ Y) εA q ≫ cohomologyPullbackMap R f q b =
      HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (sectionsPullback R f) _).app K ≫
            ((Γ₀ X).mapHomologicalComplex _).map k) q ≫
        resolutionComparison (Γ₀ X) εB q := by
  let J := injectiveResolution A
  let I' := injectiveResolution ((invImage f).obj A)
  let μ := lift εA (𝟙 A) J.ι
  have hμ : εA ≫ μ = J.ι := comp_lift_id εA J
  let lam := lift (mapResolutionAugmentation (invImage f) J.ι) (𝟙 _) I'.ι
  have hlam : mapResolutionAugmentation (invImage f) J.ι ≫ lam = I'.ι := comp_lift_id _ I'
  have hφ : mapResolutionAugmentation (invImage f) εA ≫
      ((invImage f).mapHomologicalComplex _).map μ ≫ lam = I'.ι := by
    rw [mapResolutionAugmentation_naturality_assoc (invImage f) εA J.ι (𝟙 A) μ
      (by rw [hμ, CategoryTheory.Functor.map_id, Category.id_comp]),
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, hlam]
  have hnat := comparison_naturality (Γ₀ X) (mapResolutionAugmentation (invImage f) εA) εB b k
    hk (((invImage f).mapHomologicalComplex _).map μ ≫ lam)
    (lift εB (𝟙 B) (injectiveResolution B).ι) hφ (comp_lift_id εB _) q
  have hτ := (NatTrans.mapHomologicalComplex (sectionsPullback R f) (ComplexShape.up ℕ)).naturality μ
  have hτ' : HomologicalComplex.homologyMap (((Γ₀ Y).mapHomologicalComplex _).map μ) q ≫
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (sectionsPullback R f) _).app J.cocomplex) q =
      HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (sectionsPullback R f) _).app K) q ≫
        HomologicalComplex.homologyMap (((Γ₀ X).mapHomologicalComplex _).map
          (((invImage f).mapHomologicalComplex _).map μ)) q := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun φ => HomologicalComplex.homologyMap φ q) hτ
  have hcomp : comparison (Γ₀ X) I' (((invImage f).mapHomologicalComplex _).map μ ≫ lam) q =
      HomologicalComplex.homologyMap (((Γ₀ X).mapHomologicalComplex _).map
          (((invImage f).mapHomologicalComplex _).map μ)) q ≫
        comparison (Γ₀ X) I' lam q := by
    simp only [comparison, Functor.comp_map, HomologicalComplex.homologyFunctor_map,
      Functor.map_comp, HomologicalComplex.homologyMap_comp, Category.assoc]
  rw [hcomp] at hnat
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map, Category.assoc] at hnat
  rw [resolutionComparison_eq (Γ₀ Y) εA J μ hμ q, cohomologyPullbackMap, comparison]
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map, Category.assoc]
  rw [cohomologyPullback_resolutionLift_assoc R f J I' lam hlam q, reassoc_of% hτ',
    HomologicalComplex.homologyMap_comp, Category.assoc]
  exact congrArg (_ ≫ ·) hnat.symm

/-- The adjoint transpose, degree by degree, of a cochain map into the degreewise direct image
of a complex. -/
def pullbackTranspose (k : K ⟶ ((dirImage f).mapHomologicalComplex _).obj M) :
    ((invImage f).mapHomologicalComplex _).obj K ⟶ M where
  f n := ((imageAdj f).homEquiv _ _).symm (k.f n)
  comm' i j _ := by
    have h := k.comm i j
    simp only [Functor.mapHomologicalComplex_obj_d] at h ⊢
    rw [← Adjunction.homEquiv_naturality_left_symm, ← h,
      Adjunction.homEquiv_naturality_right_symm]

/-- Global sections of a cochain map into a degreewise direct image, as a map to the global
sections of the original complex: the termwise section pullback followed by global sections
of the adjoint transpose. -/
def sectionsPushforwardMap (k : K ⟶ ((dirImage f).mapHomologicalComplex _).obj M) :
    ((Γ₀ Y).mapHomologicalComplex _).obj K ⟶ ((Γ₀ X).mapHomologicalComplex _).obj M :=
  (NatTrans.mapHomologicalComplex (sectionsPullback R f) _).app K ≫
    ((Γ₀ X).mapHomologicalComplex _).map (pullbackTranspose R f k)

/-- In each degree, `sectionsPushforwardMap` is global sections of the given cochain map: the
global sections of a direct image are the global sections of the original sheaf. -/
theorem sectionsPushforwardMap_f (k : K ⟶ ((dirImage f).mapHomologicalComplex _).obj M)
    (n : ℕ) :
    (sectionsPushforwardMap R f k).f n = (Γ₀ Y).map (k.f n) := by
  have h : (imageAdj f).unit.app (K.X n) ≫
      (dirImage f).map (((imageAdj f).homEquiv _ _).symm (k.f n)) = k.f n := by
    have := (imageAdj f).homEquiv_unit _ _ (((imageAdj f).homEquiv _ _).symm (k.f n))
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  change (Γ₀ Y).map ((imageAdj f).unit.app (K.X n)) ≫
      (Γ₀ Y).map ((dirImage f).map (((imageAdj f).homEquiv _ _).symm (k.f n))) =
    (Γ₀ Y).map (k.f n)
  rw [← Functor.map_comp, h]

/-- Pullback with a direct-image coefficient map, read through right resolutions: if `k` is a
cochain map from the resolution `εA` to the degreewise direct image of the resolution `εB`
lying over the coefficient map `a` in degree zero, then the comparison map of `εA` followed by the pullback is
the homology of global sections of `k` followed by the comparison map of `εB`. -/
theorem resolutionComparison_cohomologyPushforwardMap (a : A ⟶ (dirImage f).obj B)
    (k : K ⟶ ((dirImage f).mapHomologicalComplex _).obj M)
    (hk : εA.f 0 ≫ k.f 0 = a ≫ (dirImage f).map (εB.f 0)) (q : ℕ) :
    resolutionComparison (Γ₀ Y) εA q ≫ cohomologyPushforwardMap R f q a =
      HomologicalComplex.homologyMap (sectionsPushforwardMap R f k) q ≫
        resolutionComparison (Γ₀ X) εB q := by
  have hk' : mapResolutionAugmentation (invImage f) εA ≫ pullbackTranspose R f k =
      (CochainComplex.single₀ _).map (((imageAdj f).homEquiv _ _).symm a) ≫ εB := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
      mapResolutionAugmentation_f_zero]
    change (invImage f).map (εA.f 0) ≫ ((imageAdj f).homEquiv _ _).symm (k.f 0) = _
    rw [← Adjunction.homEquiv_naturality_left_symm, hk,
      Adjunction.homEquiv_naturality_right_symm]
    rfl
  exact resolutionComparison_cohomologyPullbackMap R f εA εB _ _ hk' q

end Langlands.Cohomology.TopologicalDerivedSections
