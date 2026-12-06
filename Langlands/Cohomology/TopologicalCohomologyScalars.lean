import Langlands.Cohomology.TopologicalCohomologyPullbackResolution
import Langlands.Cohomology.AdditiveAdjunction
import Langlands.Cohomology.ExactBaseChange.InjectiveAcyclic
import Langlands.Cohomology.ExactBaseChange.PullbackFunctoriality
import Langlands.Cohomology.SingularCochainSheaf.FlasqueModule
import Langlands.Sheaf.RestrictScalarsSheaf

/-! # Scalar restriction in ordinary topological cohomology -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Langlands.Cohomology.TopologicalDerivedSections

open Langlands.Sheaf
open AcyclicResolution ExactBaseChange

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

set_option hygiene false in
local notation "Res" => ModuleCat.restrictScalars.{u} φ
set_option hygiene false in
local notation "Ext" => ModuleCat.extendScalars.{u, u, u} φ
set_option hygiene false in
local notation "sheafRes(" T ")" => RestrictScalarsSheaf.functor (X := T) φ
set_option hygiene false in
local notation "Γ₀" T:max L:max => Langlands.Sheaf.CompactSupport.globalSections (X := T) (R := L)

variable (X : TopCat.{u})

private instance sheafRestrictScalars_preservesHomology : (sheafRes(X)).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (RestrictScalarsSheaf.map_exact φ)

private instance sheafRestrictScalars_preservesFiniteLimits :
    PreservesFiniteLimits (sheafRes(X)) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

private instance moduleRestrictScalars_preservesHomology : (Res).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro C hC
  rw [ShortComplex.moduleCat_exact_iff] at hC ⊢
  exact hC

private instance moduleRestrictScalars_preservesFiniteLimits : PreservesFiniteLimits (Res) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

/-- Taking sections after restricting coefficients gives the restricted
module of sections. -/
def sectionsRestrictScalarsIso : Γ₀ X S ⋙ Res ≅ sheafRes(X) ⋙ Γ₀ X R :=
  Iso.refl _

/-- Ordinary cohomology commutes with restriction of scalars. The
comparison is induced by the section comparison and the images of
injectives under scalar restriction are flasque. -/
def cohomologyRestrictScalarsIso (n : ℕ) :
    ordinaryCohomology X S n ⋙ Res ≅ sheafRes(X) ⋙ ordinaryCohomology X R n :=
  ExactBaseChange.baseChangeIsoOfInjectiveAcyclic (sectionsRestrictScalarsIso φ X).hom
    (fun I _ k => by
      have : I.IsFlasque := CompactSoft.isFlasque_of_injective I
      have : ((sheafRes(X)).obj I).IsFlasque := RestrictScalarsSheaf.isFlasque φ I
      exact ModuleFlasque.isZero_ordinaryCohomology_succ_of_isFlasque k _) n

theorem resolutionComparison_cohomologyRestrictScalarsIso {A : ModuleSheaf X S}
    {K : CochainComplex (ModuleSheaf X S) ℕ} (ε : (CochainComplex.single₀ _).obj A ⟶ K)
    [QuasiIso ε] (n : ℕ) :
    (Res).map (resolutionComparison (Γ₀ X S) ε n) ≫
        (cohomologyRestrictScalarsIso φ X n).hom.app A =
      (asIso (LeftExactHomology.homologyNatTrans Res (ComplexShape.up ℕ) n)).inv.app
        (((Γ₀ X S).mapHomologicalComplex _).obj K) ≫
          resolutionComparison (Γ₀ X R) (mapResolutionAugmentation (sheafRes(X)) ε) n := by
  let ε' := mapResolutionAugmentation (sheafRes(X)) ε
  have : QuasiIso ε' := ExactBaseChange.quasiIso_mapResolutionAugmentation _ ε
  have h := resolutionComparison_baseChangeNatTrans (sectionsRestrictScalarsIso φ X).hom
    (ε := ε) (ε' := ε') (ψ := 𝟙 _) (Φ := 𝟙 _)
    (Category.comp_id _) (fun k => rfl) n
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  have he := NatIso.isIso_inv_app (LeftExactHomology.homologyNatTrans Res (ComplexShape.up ℕ) n)
    (((Γ₀ X S).mapHomologicalComplex _).obj K)
  erw [he]
  exact h

/-- A sheaf morphism into a restricted coefficient sheaf induces a linear
cohomology map from the extension of scalars to the original target. -/
def cohomologyScalarExtensionMap (n : ℕ) {A : ModuleSheaf X R} {B : ModuleSheaf X S}
    (f : A ⟶ (sheafRes(X)).obj B) :
    (Ext).obj ((ordinaryCohomology X R n).obj A) ⟶ (ordinaryCohomology X S n).obj B :=
  ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).homEquiv _ _).symm
    ((ordinaryCohomology X R n).map f ≫ (cohomologyRestrictScalarsIso φ X n).inv.app B)

variable {X Y : TopCat.{u}} (g : X ⟶ Y)

/-- Scalar restriction of a pullback coefficient morphism, defined by
restricting its adjoint direct-image morphism. -/
def restrictScalarsPullbackMap {A : ModuleSheaf Y S} {B : ModuleSheaf X S}
    (a : (TopCat.Sheaf.pullback (ModuleCat.{u} S) g).obj A ⟶ B) :
    (TopCat.Sheaf.pullback (ModuleCat.{u} R) g).obj ((sheafRes(Y)).obj A) ⟶
      (sheafRes(X)).obj B :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) g).homEquiv _ _).symm
    ((sheafRes(Y)).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} S) g).homEquiv _ _ a))

set_option hygiene false in
local notation "dirImage" L:max => TopCat.Sheaf.pushforward (ModuleCat.{u} L) g

private theorem restrictScalars_cohomologyPushforwardMap (n : ℕ)
    {A : ModuleSheaf Y S} {B : ModuleSheaf X S} (a : A ⟶ (dirImage S).obj B) :
    (Res).map (cohomologyPushforwardMap S g n a) ≫
        (cohomologyRestrictScalarsIso φ X n).hom.app B =
      (cohomologyRestrictScalarsIso φ Y n).hom.app A ≫
        cohomologyPushforwardMap R g n (B := (sheafRes(X)).obj B) ((sheafRes(Y)).map a) := by
  let c := ComplexShape.up ℕ
  let J := injectiveResolution A
  let I := injectiveResolution B
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} S) g
  let a' := (adj.homEquiv _ _).symm a
  let ε := mapResolutionAugmentation (TopCat.Sheaf.pullback (ModuleCat.{u} S) g) J.ι
  have : QuasiIso ε := ExactBaseChange.quasiIso_mapResolutionAugmentation _ J.ι
  let b := lift ε a' I.ι
  have : (dirImage S).Additive := { map_add := by intros; rfl }
  let k := (Langlands.Cohomology.complexAdjunction adj c).homEquiv _ _ b
  have hk : J.ι.f 0 ≫ k.f 0 = a ≫ (dirImage S).map (I.ι.f 0) := by
    have h := congrArg (fun t => HomologicalComplex.Hom.f t 0) (comp_lift ε a' I.ι)
    simp only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] at h
    change (TopCat.Sheaf.pullback (ModuleCat.{u} S) g).map (J.ι.f 0) ≫ b.f 0 =
      a' ≫ I.ι.f 0 at h
    change J.ι.f 0 ≫ adj.homEquiv _ _ (b.f 0) = _
    erw [← adj.homEquiv_naturality_left, h, adj.homEquiv_naturality_right,
      Equiv.apply_symm_apply]
  let resY := sheafRes(Y)
  let resX := sheafRes(X)
  let εA := mapResolutionAugmentation resY J.ι
  let εB := mapResolutionAugmentation resX I.ι
  have : QuasiIso εA := ExactBaseChange.quasiIso_mapResolutionAugmentation _ J.ι
  have : QuasiIso εB := ExactBaseChange.quasiIso_mapResolutionAugmentation _ I.ι
  let k' : (resY.mapHomologicalComplex c).obj J.cocomplex ⟶
      ((dirImage R).mapHomologicalComplex c).obj ((resX.mapHomologicalComplex c).obj I.cocomplex) :=
    (resY.mapHomologicalComplex c).map k
  have hk' : εA.f 0 ≫ k'.f 0 = resY.map a ≫ (dirImage R).map (εB.f 0) := by
    change resY.map (J.ι.f 0) ≫ resY.map (k.f 0) =
      resY.map a ≫ resY.map ((dirImage S).map (I.ι.f 0))
    rw [← Functor.map_comp, ← Functor.map_comp, hk]
  let K := sectionsPushforwardMap S g k
  have hK : sectionsPushforwardMap R g k' = ((Res).mapHomologicalComplex c).map K := by
    apply HomologicalComplex.hom_ext
    intro m
    rw [sectionsPushforwardMap_f]
    change (Γ₀ Y R).map (resY.map (k.f m)) = (Res).map ((sectionsPushforwardMap S g k).f m)
    rw [sectionsPushforwardMap_f]
    rfl
  let ν := (asIso (LeftExactHomology.homologyNatTrans Res c n)).inv
  let j := resolutionComparison (Γ₀ Y S) J.ι n
  have : IsIso j := by
    change IsIso (resolutionComparison (Γ₀ Y S) (injectiveResolution A).ι n)
    rw [resolutionComparison_injectiveResolution]
    infer_instance
  apply (cancel_epi ((Res).map j)).mp
  rw [← Category.assoc, ← Functor.map_comp, resolutionComparison_cohomologyPushforwardMap S g J.ι I.ι a k hk,
    Functor.map_comp, Category.assoc, resolutionComparison_cohomologyRestrictScalarsIso,
    ← Category.assoc ((Res).map j), resolutionComparison_cohomologyRestrictScalarsIso,
    Category.assoc, resolutionComparison_cohomologyPushforwardMap R g εA εB (resY.map a) k' hk', hK]
  have hν := ν.naturality_assoc K (resolutionComparison (Γ₀ X R) εB n)
  exact hν

/-- Ordinary cohomology pullback commutes with scalar restriction when the
coefficient map is restricted in the direct-image convention. -/
theorem cohomologyRestrictScalarsIso_pullback (n : ℕ) {A : ModuleSheaf Y S} {B : ModuleSheaf X S}
    (a : (TopCat.Sheaf.pullback (ModuleCat.{u} S) g).obj A ⟶ B) :
    (Res).map (cohomologyPullbackMap S g n a) ≫
        (cohomologyRestrictScalarsIso φ X n).hom.app B =
      (cohomologyRestrictScalarsIso φ Y n).hom.app A ≫
        cohomologyPullbackMap R g n (restrictScalarsPullbackMap φ g a) := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} S) g
  have h := restrictScalars_cohomologyPushforwardMap φ g n (adj.homEquiv _ _ a)
  change (Res).map (cohomologyPullbackMap S g n ((adj.homEquiv _ _).symm (adj.homEquiv _ _ a))) ≫
      (cohomologyRestrictScalarsIso φ X n).hom.app B = _ at h
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- Scalar extension in cohomology commutes with pullback when the
coefficient square commutes after restriction of scalars. -/
theorem cohomologyScalarExtensionMap_pullback (n : ℕ)
    {A : ModuleSheaf Y R} {A' : ModuleSheaf X R} {B : ModuleSheaf Y S} {B' : ModuleSheaf X S}
    (a : (TopCat.Sheaf.pullback (ModuleCat.{u} R) g).obj A ⟶ A')
    (b : (TopCat.Sheaf.pullback (ModuleCat.{u} S) g).obj B ⟶ B')
    (s : A ⟶ (sheafRes(Y)).obj B) (t : A' ⟶ (sheafRes(X)).obj B')
    (h : (TopCat.Sheaf.pullback (ModuleCat.{u} R) g).map s ≫
        restrictScalarsPullbackMap φ g b = a ≫ t) :
    (Ext).map (cohomologyPullbackMap R g n a) ≫ cohomologyScalarExtensionMap φ X n t =
      cohomologyScalarExtensionMap φ Y n s ≫ cohomologyPullbackMap S g n b := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ
  let H := ordinaryCohomology X R n
  let H' := ordinaryCohomology Y R n
  let c := cohomologyPullback R g n
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  change cohomologyPullbackMap R g n a ≫
      adj.homEquiv _ _ ((adj.homEquiv _ _).symm
        (H.map t ≫ (cohomologyRestrictScalarsIso φ X n).inv.app B')) =
    adj.homEquiv _ _ ((adj.homEquiv _ _).symm
      (H'.map s ≫ (cohomologyRestrictScalarsIso φ Y n).inv.app B)) ≫
      (Res).map (cohomologyPullbackMap S g n b)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply (cancel_mono ((cohomologyRestrictScalarsIso φ X n).hom.app B')).mp
  have he := cohomologyRestrictScalarsIso_pullback φ g n b
  simp only [Category.assoc, Iso.inv_hom_id_app, he, Iso.inv_hom_id_app_assoc]
  change (c.app A ≫ H.map a) ≫ H.map t =
    H'.map s ≫ c.app ((sheafRes(Y)).obj B) ≫ H.map (restrictScalarsPullbackMap φ g b)
  rw [Category.assoc, ← H.map_comp, ← h, H.map_comp, c.naturality_assoc]
  rfl

end Langlands.Cohomology.TopologicalDerivedSections
