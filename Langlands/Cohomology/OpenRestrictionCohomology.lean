import Langlands.Cohomology.TopologicalCohomologyPullbackResolution
import Langlands.Cohomology.DerivedComparison
import Langlands.Topology.LocalHomeomorphInverseImage
import Langlands.Sheaf.LocallyConstantFunctions
import Langlands.Topology.ConstantModuleSheaf
import Langlands.Cohomology.HomologyPresheafStalks
import Langlands.Cohomology.LocallyConstantHomotopyInvariance

/-! # Cohomology of open subsets read on the sections of an injective resolution -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Cohomology.OpenRestriction

open Langlands.Cohomology.TopologicalDerivedSections Langlands.Cohomology.AcyclicResolution
  Langlands.Cohomology.HomologyPresheaf

variable {T : TopCat.{u}} (R : Type u) [CommRing R]

local notation "Γ₀" Y:max => Langlands.Sheaf.CompactSupport.globalSections (X := Y) (R := R)

/-- The open subset `U` as a topological space. -/
abbrev space (U : Opens T) : TopCat.{u} := (Opens.toTopCat T).obj U

/-- The inclusion of a smaller open subset as a continuous map. -/
abbrev inclusion {U U' : Opens T} (i : U' ⟶ U) : space U' ⟶ space U :=
  (Opens.toTopCat T).map i

/-- Restriction of sheaves of modules to an open subset `U`: the sections over an open `V` of
`U` are the sections over the image of `V` in `T`. -/
abbrev restrict (U : Opens T) : ModuleSheaf T R ⥤ ModuleSheaf (space U) R :=
  (Opens.isOpenEmbedding U).sheafPullback (ModuleCat.{u} R)

/-- Restriction to an open subset is the restriction along the open inclusion viewed as a local
homeomorphism. -/
def restrictIso (U : Opens T) :
    restrict R U ≅ TopCat.LocalHomeomorphOver.restriction (Opens.inclusion' U)
      (Opens.isOpenEmbedding U).isLocalHomeomorph R :=
  ((Opens.isOpenEmbedding U).sheafPullbackIso (ModuleCat.{u} R)).symm ≪≫
    (TopCat.LocalHomeomorphOver.restrictionIsoOrdinary _ _ R).symm

instance (U : Opens T) : (restrict R U).Additive :=
  Functor.additive_of_iso (restrictIso R U).symm

instance (U : Opens T) : PreservesFiniteLimits (restrict R U) :=
  preservesFiniteLimits_of_natIso (restrictIso R U).symm

instance (U : Opens T) : PreservesFiniteColimits (restrict R U) :=
  preservesFiniteColimits_of_natIso (restrictIso R U).symm

instance (U : Opens T) : (restrict R U).PreservesInjectiveObjects where
  injective_obj h := Injective.of_iso ((restrictIso R U).app _).symm
    ((TopCat.LocalHomeomorphOver.restriction _ _ R).injective_obj_of_injective h)

theorem functor_obj_top (U : Opens T) : (Opens.isOpenEmbedding U).functor.obj ⊤ = U := by
  ext x
  simp

/-- Sections over `U` are the global sections of the restriction to `U`. -/
def sectionsOverIso (U : Opens T) : sectionsOver R U ≅ restrict R U ⋙ Γ₀ (space U) :=
  NatIso.ofComponents (fun F => F.obj.mapIso (eqToIso (functor_obj_top U)).op) (by
    intro F F' φ
    exact (φ.hom.naturality _).symm)

/-- For opens `U' ≤ U`, the restriction from `U` to `U'`, followed by the direct image along the
inclusion of `U'` in `U`. -/
def restrictMap {U U' : Opens T} (i : U' ⟶ U) :
    restrict R U ⟶ restrict R U' ⋙ TopCat.Sheaf.pushforward (ModuleCat.{u} R) (inclusion i) where
  app F := ObjectProperty.homMk
    { app V := F.obj.map (homOfLE (by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨(Opens.toTopCat T).map i y, hy, rfl⟩)).op
      naturality V W g := by
        change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
        rw [← F.obj.map_comp, ← F.obj.map_comp]
        rfl }
  naturality F F' φ := by
    apply Sheaf.hom_ext
    ext V : 2
    exact (φ.hom.naturality _).symm

variable {G : ModuleSheaf T R} (I : InjectiveResolution G)

/-- The restriction of an injective resolution to an open subset. -/
abbrev restrictResolution (U : Opens T) : InjectiveResolution ((restrict R U).obj G) :=
  DerivedComparison.mapInjectiveResolution (restrict R U) I

/-- The complex of sections of `I` over `U` is the complex of global sections of its
restriction. -/
def sectionsComplexIso (U : Opens T) :
    ((sectionsOver R U).mapHomologicalComplex _).obj I.cocomplex ≅
      ((Γ₀ (space U)).mapHomologicalComplex _).obj (restrictResolution R I U).cocomplex :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (sectionsOverIso R U).app (I.cocomplex.X n))
    (fun n m _ => ((sectionsOverIso R U).hom.naturality (I.cocomplex.d n m)).symm)

/-- The cohomology of the sections of `I` over `U` is the cohomology of `U` with coefficients in
the restriction of `G`. -/
def sectionsCohomologyMap (U : Opens T) (q : ℕ) :
    (((sectionsOver R U).mapHomologicalComplex _).obj I.cocomplex).homology q ⟶
      (ordinaryCohomology (space U) R q).obj ((restrict R U).obj G) :=
  HomologicalComplex.homologyMap (sectionsComplexIso R I U).hom q ≫
    resolutionComparison (Γ₀ (space U)) (restrictResolution R I U).ι q

theorem isIso_sectionsCohomologyMap (U : Opens T) (q : ℕ) :
    IsIso (sectionsCohomologyMap R I U q) := by
  have := LocallyConstantCohomology.isIso_resolutionComparison_injective (Γ₀ (space U))
    (restrictResolution R I U) q
  unfold sectionsCohomologyMap
  infer_instance

/-- The identification of the cohomology of sections over `U` with the cohomology of `U` is
compatible with restriction to a smaller open subset `U'`: restriction of sections corresponds
to pullback along the inclusion with the restriction coefficient map. -/
@[reassoc]
theorem sectionsCohomologyMap_naturality {U U' : Opens T} (i : U' ⟶ U) (q : ℕ) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (sectionsRestriction R i) _).app I.cocomplex) q ≫
      sectionsCohomologyMap R I U' q =
    sectionsCohomologyMap R I U q ≫
      cohomologyPushforwardMap R (inclusion i) q ((restrictMap R i).app G) := by
  let k : (restrictResolution R I U).cocomplex ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) (inclusion i)).mapHomologicalComplex _).obj
        (restrictResolution R I U').cocomplex :=
    (NatTrans.mapHomologicalComplex (restrictMap R i) _).app I.cocomplex
  have hk : (restrictResolution R I U).ι.f 0 ≫ k.f 0 =
      (restrictMap R i).app G ≫ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) (inclusion i)).map
        ((restrictResolution R I U').ι.f 0) := by
    rw [DerivedComparison.mapInjectiveResolution_ι_f_zero,
      DerivedComparison.mapInjectiveResolution_ι_f_zero]
    exact ((restrictMap R i).naturality (I.ι.f 0))
  unfold sectionsCohomologyMap
  rw [Category.assoc, resolutionComparison_cohomologyPushforwardMap R (inclusion i) _ _ _ k hk q,
    ← HomologicalComplex.homologyMap_comp_assoc, ← HomologicalComplex.homologyMap_comp_assoc]
  congr 2
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, sectionsPushforwardMap_f]
  change (I.cocomplex.X n).obj.map _ ≫ (I.cocomplex.X n).obj.map _ =
    (I.cocomplex.X n).obj.map _ ≫ (I.cocomplex.X n).obj.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

section Coefficients

variable {X Y : TopCat.{u}}

set_option hygiene false in
local notation "dirImage" f:max => TopCat.Sheaf.pushforward (ModuleCat.{u} R) f
set_option hygiene false in
local notation "imageAdj" f:max => TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f

/-- A coefficient map on the target side composes into the direct-image coefficient map. -/
@[reassoc]
theorem cohomologyPushforwardMap_comp_map (f : X ⟶ Y) (q : ℕ) {A : ModuleSheaf Y R}
    {B B' : ModuleSheaf X R} (a : A ⟶ (dirImage f).obj B) (b : B ⟶ B') :
    cohomologyPushforwardMap R f q a ≫ (ordinaryCohomology X R q).map b =
      cohomologyPushforwardMap R f q (a ≫ (dirImage f).map b) := by
  simp only [cohomologyPushforwardMap, cohomologyPullbackMap, Category.assoc, ← Functor.map_comp,
    Adjunction.homEquiv_naturality_right_symm]

/-- A coefficient map on the source side composes into the direct-image coefficient map. -/
@[reassoc]
theorem map_comp_cohomologyPushforwardMap (f : X ⟶ Y) (q : ℕ) {A A' : ModuleSheaf Y R}
    {B : ModuleSheaf X R} (b : A' ⟶ A) (a : A ⟶ (dirImage f).obj B) :
    (ordinaryCohomology Y R q).map b ≫ cohomologyPushforwardMap R f q a =
      cohomologyPushforwardMap R f q (b ≫ a) := by
  have hn := (cohomologyPullback R f q).naturality b
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  simp only [cohomologyPushforwardMap, cohomologyPullbackMap, reassoc_of% hn, ← Functor.map_comp,
    Adjunction.homEquiv_naturality_left_symm]

end Coefficients

section LocallyConstant

open Langlands.Sheaf

variable (M : Type u) [AddCommGroup M] [Module R M]

/-- An open subset of `U` maps onto its image in `T`. -/
def toImage (U : Opens T) (V : Opens (space U)) :
    C(V, (Opens.isOpenEmbedding U).functor.obj V) where
  toFun v := ⟨v.1.1, v.1, v.2, rfl⟩
  continuous_toFun := by fun_prop

/-- The image in `T` of an open subset of `U` maps back to it. -/
def ofImage (U : Opens T) (V : Opens (space U)) :
    C((Opens.isOpenEmbedding U).functor.obj V, V) where
  toFun x := ⟨⟨x.1, by obtain ⟨v, _, hv⟩ := x.2; rw [← hv]; exact v.2⟩, by
    obtain ⟨v, hvV, hv⟩ := x.2
    have : v = ⟨x.1, by rw [← hv]; exact v.2⟩ := Subtype.ext hv
    rw [← this]
    exact hvV⟩
  continuous_toFun := by fun_prop

/-- The restriction to `U` of the sheaf of locally constant functions on `T` is the sheaf of
locally constant functions on `U`. -/
def lcRestrictIso (U : Opens T) :
    (restrict R U).obj (LocallyConstantFunctions.sheaf T R M) ≅
      LocallyConstantFunctions.sheaf (space U) R M :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun V =>
    { hom := ModuleCat.ofHom (LocallyConstant.comapₗ R (toImage U V.unop))
      inv := ModuleCat.ofHom (LocallyConstant.comapₗ R (ofImage U V.unop))
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl))

/-- Restriction of locally constant functions from `U` to `U'` is composition with the
inclusion. -/
theorem lcRestrictIso_restrictMap {U U' : Opens T} (i : U' ⟶ U) :
    (lcRestrictIso R M U).inv ≫ (restrictMap R i).app (LocallyConstantFunctions.sheaf T R M) ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{u} R) (inclusion i)).map (lcRestrictIso R M U').hom =
    LocallyConstantFunctions.comapHom R M (inclusion i) :=
  rfl

/-- The sheaf of locally constant functions with values in a module is the constant sheaf. -/
def constantSheafIso (X : TopCat.{u}) (N : ModuleCat.{u} R) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj N ≅
      LocallyConstantFunctions.sheaf X R N :=
  TopCat.constantModuleSheafIso X R N ≪≫
    ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))

variable {M} (e : G ≅ LocallyConstantFunctions.sheaf T R M)

/-- The coefficient isomorphism on `U` induced by an identification of `G` with the sheaf of
locally constant functions. -/
abbrev restrictCoeffIso (U : Opens T) :
    (restrict R U).obj G ≅ LocallyConstantFunctions.sheaf (space U) R M :=
  (restrict R U).mapIso e ≪≫ lcRestrictIso R M U

/-- When `G` is identified with the sheaf of locally constant `M`-valued functions, the
cohomology of the sections of an injective resolution of `G` over `U` is the cohomology of `U`
with locally constant coefficients. -/
def lcSectionsCohomologyIso (U : Opens T) (q : ℕ) :
    (((sectionsOver R U).mapHomologicalComplex _).obj I.cocomplex).homology q ≅
      LocallyConstantCohomology.lcCohomology R M (space U) q :=
  haveI := isIso_sectionsCohomologyMap R I U q
  asIso (sectionsCohomologyMap R I U q) ≪≫
    (ordinaryCohomology (space U) R q).mapIso (restrictCoeffIso R e U)

/-- Restriction of sections corresponds to pullback along the inclusion. -/
theorem lcSectionsCohomologyIso_naturality {U U' : Opens T} (i : U' ⟶ U) (q : ℕ) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (sectionsRestriction R i) _).app I.cocomplex) q ≫
      (lcSectionsCohomologyIso R I e U' q).hom =
    (lcSectionsCohomologyIso R I e U q).hom ≫
      LocallyConstantCohomology.lcPullback R M (inclusion i) q := by
  have hc : (restrictCoeffIso R e U).hom ≫ LocallyConstantFunctions.comapHom R M (inclusion i) =
      (restrictMap R i).app G ≫ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) (inclusion i)).map
        (restrictCoeffIso R e U').hom := by
    rw [← lcRestrictIso_restrictMap]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
      Functor.map_comp]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact ((restrictMap R i).naturality e.hom)
  simp only [lcSectionsCohomologyIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom,
    Category.assoc, LocallyConstantCohomology.lcPullback]
  rw [map_comp_cohomologyPushforwardMap]
  rw [show ((restrict R U).map e.hom ≫ (lcRestrictIso R M U).hom) ≫
      LocallyConstantFunctions.comapHom R M (inclusion i) = _ from hc,
    ← cohomologyPushforwardMap_comp_map, sectionsCohomologyMap_naturality_assoc]
  rfl

end LocallyConstant

end Langlands.Cohomology.OpenRestriction
