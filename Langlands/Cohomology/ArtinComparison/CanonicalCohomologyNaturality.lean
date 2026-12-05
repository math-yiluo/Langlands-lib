import Langlands.Cohomology.ArtinComparison.CanonicalRestrictionNaturality
import Langlands.Cohomology.ExactBaseChange.PullbackFunctoriality
import Langlands.Cohomology.TopologicalCohomologyPullbackResolution
import Langlands.Geometry.EtaleDerivedRestrictionComparison

/-! # Naturality on cohomology for the canonical Artin comparison -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Cohomology.AcyclicResolution
open Langlands.Cohomology.ExactBaseChange
open Langlands.Geometry.EtaleDerivedSections

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section IdentityTarget

open LeftExactHomology

variable {D : Type*} [Category* D] [Abelian D]

private theorem toCycles_identity (S : ShortComplex D) :
    toCycles (𝟭 D) S = 𝟙 S.cycles := by
  apply (cancel_mono S.iCycles).mp
  exact (toCycles_iCycles (𝟭 D) S).trans (Category.id_comp S.iCycles).symm

private theorem homologyNatTrans_identity_app {ι : Type*} {c : ComplexShape ι}
    (n : ι) (K : HomologicalComplex D c) :
    (homologyNatTrans (𝟭 D) c n).app K = 𝟙 (K.homology n) := by
  let S := K.sc n
  change homologyHom (𝟭 D) S = 𝟙 S.homology
  apply (cancel_epi (toCycles (𝟭 D) S ≫ S.homologyπ)).mp
  have h : (toCycles (𝟭 D) S ≫ S.homologyπ) ≫ homologyHom (𝟭 D) S = S.homologyπ :=
    (Category.assoc _ _ _).trans (toCycles_homologyπ_homologyHom (𝟭 D) S)
  rw [h, toCycles_identity]
  simp only [Category.comp_id]
  exact (Category.id_comp S.homologyπ).symm

variable {C E : Type*} [Category* C] [Abelian C] [HasInjectiveResolutions C]
  [Category* E] [Abelian E] [HasInjectiveResolutions E]
  {G : C ⥤ D} [G.Additive] {H : E ⥤ D} [H.Additive]
  {P : C ⥤ E} [P.Additive] [PreservesFiniteLimits P] [P.PreservesHomology]

private theorem derivedNatTrans_identity_app (A : C) (n : ℕ) :
    (derivedNatTrans (𝟭 D) G n).app A =
      (NatTrans.rightDerived (Functor.rightUnitor G).hom n).app A := by
  let I := injectiveResolution A
  rw [derivedNatTrans_app (𝟭 D) G I, derivedHom,
    InjectiveResolution.rightDerived_app_eq (Functor.rightUnitor G).hom I]
  have h : (NatTrans.mapHomologicalComplex (Functor.rightUnitor G).hom _).app I.cocomplex =
      𝟙 ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) := by
    ext q
    rfl
  rw [h, homologyNatTrans_identity_app]
  let K := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let e := (I.isoRightDerivedObj (G ⋙ 𝟭 D) n).hom
  let e' := (I.isoRightDerivedObj G n).inv
  exact congrArg (fun p => e ≫ p ≫ e')
    ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map_id K).symm

private theorem baseChangeNatTrans_identity_target (τ : G ⟶ P ⋙ H) (n : ℕ) :
    (Functor.rightUnitor (G.rightDerived n)).inv ≫
        baseChangeNatTrans ((Functor.rightUnitor G).hom ≫ τ) n =
      exactPullbackNatTrans τ n := by
  apply NatTrans.ext
  funext A
  rw [NatTrans.comp_app, baseChangeNatTrans_app, NatTrans.rightDerived_comp]
  simp only [Functor.rightUnitor_inv_app, NatTrans.comp_app, Category.id_comp, Category.assoc]
  rw [← derivedNatTrans_identity_app, IsIso.inv_hom_id_assoc]
  rfl

end IdentityTarget

section EtalePullback

open Langlands.Geometry.EtalePullback

universe u

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] (R : Type u) [CommRing R]

private theorem etaleCohomologyMap_eq (q : ℕ) :
    cohomologyMap f R q = exactPullbackNatTrans (sectionsMap f R) q := by
  apply NatTrans.ext
  funext F
  let I := injectiveResolution F
  let J := restrictedResolution f R I
  let P := restriction f (ModuleCat.{u} R)
  let Γ := sections X R
  let Γ' := sections Y R
  have hψ : mapResolutionAugmentation P I.ι ≫ 𝟙 J.cocomplex = J.ι :=
    Category.comp_id J.ι
  have hi := resolutionComparison_injectiveResolution Γ F q
  have hj : resolutionComparison Γ' J.ι q = (J.isoRightDerivedObj Γ' q).inv := by
    rw [resolutionComparison_eq Γ' J.ι J (𝟙 _) (Category.comp_id _) q]
    let M := Γ'.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) q
    change M.map (𝟙 J.cocomplex) ≫ (J.isoRightDerivedObj Γ' q).inv = _
    exact (congrArg (· ≫ (J.isoRightDerivedObj Γ' q).inv) (M.map_id J.cocomplex)).trans
      (Category.id_comp _)
  have hp : pullbackComplexMap (sectionsMap f R) (𝟙 J.cocomplex) =
      resolutionSectionsMap f R I := by
    ext n : 1
    rw [pullbackComplexMap_f, HomologicalComplex.id_f]
    let s := (sectionsMap f R).app (I.cocomplex.X n)
    exact (congrArg (s ≫ ·) (Γ'.map_id (J.cocomplex.X n))).trans (Category.comp_id s)
  have hh := resolutionComparison_exactPullbackNatTrans (sectionsMap f R) I.ι J.ι
    (𝟙 J.cocomplex) hψ q
  rw [hp, hi, hj] at hh
  apply (cancel_epi (I.isoRightDerivedObj Γ q).inv).mp
  rw [hh, cohomologyMap_app]
  exact Iso.inv_hom_id_assoc (I.isoRightDerivedObj Γ q) _

end EtalePullback

section OrdinaryPullback

open Langlands.Cohomology.TopologicalDerivedSections

universe u

variable {X Y : TopCat.{u}} (R : Type u) [CommRing R] (f : X ⟶ Y)

set_option hygiene false in
local notation "Γ₀" T:max => Langlands.Sheaf.CompactSupport.globalSections (X := T) (R := R)
set_option hygiene false in
local notation "P" => TopCat.Sheaf.pullback (ModuleCat.{u} R) f

private theorem ordinaryCohomologyPullback_eq (q : ℕ) :
    cohomologyPullback R f q = exactPullbackNatTrans (sectionsPullback R f) q := by
  apply NatTrans.ext
  funext H
  let I := injectiveResolution H
  let J := injectiveResolution ((P).obj H)
  have := ExactBaseChange.quasiIso_mapResolutionAugmentation (P) I.ι
  let φ := lift (mapResolutionAugmentation (P) I.ι) (𝟙 ((P).obj H)) J.ι
  have hφ : mapResolutionAugmentation (P) I.ι ≫ φ = J.ι := comp_lift_id _ J
  have hφ' : mapResolutionAugmentation (P) I.ι ≫ φ =
      (CochainComplex.single₀ _).map (𝟙 ((P).obj H)) ≫ J.ι := by
    have hid := (CochainComplex.single₀ _).map_id ((P).obj H)
    exact hφ.trans ((congrArg (· ≫ J.ι) hid).trans (Category.id_comp J.ι)).symm
  have hcl := resolutionComparison_cohomologyPullbackMap R f I.ι J.ι
    (𝟙 ((P).obj H)) φ hφ' q
  have hid : cohomologyPullbackMap R f q (𝟙 ((P).obj H)) =
      (cohomologyPullback R f q).app H := by
    let p := (cohomologyPullback R f q).app H
    exact (congrArg (p ≫ ·) ((ordinaryCohomology X R q).map_id ((P).obj H))).trans
      (Category.comp_id p)
  rw [hid] at hcl
  have hpb : pullbackComplexMap (sectionsPullback R f) φ =
      (NatTrans.mapHomologicalComplex (sectionsPullback R f) _).app I.cocomplex ≫
        ((Γ₀ X).mapHomologicalComplex _).map φ := by
    ext n : 1
    exact pullbackComplexMap_f (sectionsPullback R f) φ n
  let e := resolutionComparison (Γ₀ Y) I.ι q
  have : IsIso e := isIso_resolutionComparison_injectiveResolution H q
  have he := resolutionComparison_exactPullbackNatTrans (sectionsPullback R f) I.ι J.ι φ hφ q
  rw [hpb] at he
  exact (cancel_epi e).mp (hcl.trans he.symm)

end OrdinaryPullback

section ArtinComparison

open Langlands.Cohomology.TopologicalDerivedSections (ordinaryCohomology cohomologyPullback
  sectionsPullback)
open Langlands.Geometry.EtalePullback (restriction cohomologyMap sectionsMap)

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (U : X.left.Etale)
  (R : Type) [CommRing R]

set_option hygiene false in
local notation "Y" => ((complexEtaleOver X).obj U).left
set_option hygiene false in
local notation "A" => (classicalSiteMap X).obj U
set_option hygiene false in
local notation "T" => restrictToEtaleObject X R U
set_option hygiene false in
local notation "P" => restriction U.hom (ModuleCat.{0} R)
set_option hygiene false in
local notation "B" => TopCat.LocalHomeomorphOver.restrictionIsoOrdinary (A).hom (A).prop R
set_option hygiene false in
local notation "Γ₀" Z:max => Langlands.Sheaf.CompactSupport.globalSections
  (X := complexPoints Z) (R := R)

private instance : LocallyOfFiniteType (Y).hom :=
  inferInstanceAs (LocallyOfFiniteType (U.hom ≫ X.hom))

private instance : (T).Additive :=
  inferInstanceAs (TopCat.LocalHomeomorphOver.restriction (A).hom (A).prop R).Additive

private instance : PreservesFiniteLimits (T) :=
  inferInstanceAs (PreservesFiniteLimits (TopCat.LocalHomeomorphOver.restriction (A).hom (A).prop R))

private instance : (T).PreservesHomology :=
  inferInstanceAs (TopCat.LocalHomeomorphOver.restriction (A).hom (A).prop R).PreservesHomology

/-- Ordinary cohomology pullback to the complex points of the small étale object,
using local-homeomorphism restriction for the coefficients. -/
def cohomologyRestrictToEtaleObject (q : ℕ) :
    ordinaryCohomology (complexPoints X) R q ⟶
      T ⋙ ordinaryCohomology (complexPoints Y) R q :=
  cohomologyPullback R (A).hom q ≫
    Functor.whiskerRight (B).inv (ordinaryCohomology (complexPoints Y) R q)

private theorem cohomologyRestrictToEtaleObject_eq (q : ℕ) :
    cohomologyRestrictToEtaleObject X U R q =
      exactPullbackNatTrans (sectionsRestrictToEtaleObject X U R) q := by
  rw [cohomologyRestrictToEtaleObject, sectionsRestrictToEtaleObject,
    exactPullbackNatTrans_comp_whiskerRight, ← ordinaryCohomologyPullback_eq]
  rfl

private theorem cohomologyComparison_eq_exact (q : ℕ) :
    cohomologyComparison X R q = exactPullbackNatTrans (sectionsComparison X R) q :=
  baseChangeNatTrans_identity_target (sectionsComparison X R) q

set_option maxHeartbeats 800000 in
/-- The canonical Artin comparison commutes with the ordinary étale and
classical cohomology pullbacks along the structure map of a small étale object. -/
theorem cohomologyComparison_restriction_eq (q : ℕ) :
    cohomologyMap U.hom R q ≫ Functor.whiskerLeft (P) (cohomologyComparison Y R q) =
      (cohomologyComparison X R q ≫
        Functor.whiskerLeft (inverseImage X R) (cohomologyRestrictToEtaleObject X U R q)) ≫
        Functor.whiskerRight (inverseImageRestrictionIso X U R).hom
          (ordinaryCohomology (complexPoints Y) R q) := by
  have := inverseImage_additive Y R
  have := inverseImage_preservesFiniteLimits Y R
  have := inverseImage_preservesFiniteColimits Y R
  have : (inverseImage Y R).PreservesHomology := inferInstance
  have : (inverseImage X R ⋙ T).Additive := Functor.additive_of_preserves_binary_products _
  have : ((inverseImage X R) ⋙ T).PreservesHomology := preservesHomology_comp _ _
  have : (P ⋙ inverseImage Y R).PreservesHomology := preservesHomology_comp _ _
  have : PreservesFiniteLimits (inverseImage X R ⋙ T) :=
    (inverseImage X R ⋙ T).preservesFiniteLimits_of_preservesHomology
  have hτ : sectionsMap U.hom R ≫ Functor.whiskerLeft (P) (sectionsComparison Y R) =
      (sectionsComparison X R ≫
        Functor.whiskerLeft (inverseImage X R) (sectionsRestrictToEtaleObject X U R)) ≫
        Functor.whiskerRight (inverseImageRestrictionIso X U R).hom (Γ₀ Y) := by
    apply NatTrans.ext
    funext F
    simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Category.assoc] using sectionsComparison_restriction X U R F
  have h := congrArg (fun τ => exactPullbackNatTrans (α := P ⋙ inverseImage Y R) (F₂ := Γ₀ Y) τ q) hτ
  have hl := exactPullbackNatTrans_comp (α := P) (β := inverseImage Y R)
    (sectionsMap U.hom R) (sectionsComparison Y R) q
  have hr := exactPullbackNatTrans_comp (α := inverseImage X R) (β := T) (sectionsComparison X R)
    (sectionsRestrictToEtaleObject X U R) q
  have hφ := exactPullbackNatTrans_comp_whiskerRight
    (α := inverseImage X R ⋙ T) (α' := P ⋙ inverseImage Y R) (F₂ := Γ₀ Y)
    (sectionsComparison X R ≫
      Functor.whiskerLeft (inverseImage X R) (sectionsRestrictToEtaleObject X U R))
    (inverseImageRestrictionIso X U R).hom q
  rw [etaleCohomologyMap_eq, cohomologyComparison_eq_exact X R,
    cohomologyComparison_eq_exact Y R, cohomologyRestrictToEtaleObject_eq]
  exact hl.symm.trans (h.trans (hφ.trans (congrArg (· ≫ _) hr)))

/-- Componentwise étale restriction compatibility of the canonical comparison. -/
@[reassoc]
theorem cohomologyComparison_restriction (q : ℕ) (F : ModuleSheaf X.left R) :
    (cohomologyMap U.hom R q).app F ≫ (cohomologyComparison Y R q).app ((P).obj F) =
      (cohomologyComparison X R q).app F ≫
        (cohomologyRestrictToEtaleObject X U R q).app ((inverseImage X R).obj F) ≫
        (ordinaryCohomology (complexPoints Y) R q).map
          ((inverseImageRestrictionIso X U R).hom.app F) := by
  simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.assoc]
    using congrArg (fun τ => τ.app F) (cohomologyComparison_restriction_eq X U R q)

end ArtinComparison

end Langlands.Cohomology.ArtinComparison
