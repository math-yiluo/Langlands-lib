import Langlands.Cohomology.ArtinComparison.HigherDirectImageStalk
import Langlands.Cohomology.DerivedComparison
import Langlands.Topology.LocalHomeomorphRestriction

/-! # Evaluation of classical cohomology on étale objects -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Langlands.Geometry.EtaleDerivedSections

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def postTopIso {T : TopCat.{u}} (A : T.LocalHomeomorphOver) :
    (TopCat.LocalHomeomorphOver.post A.hom A.prop).obj
        ((TopCat.LocalHomeomorphOver.opensInclusion A.left).obj ⊤) ≅ A :=
  (TopCat.LocalHomeomorphOver.post A.hom A.prop).mapIso
    ((opensTopIsTerminal A.left).uniqueUpToIso
      (MorphismProperty.Over.mkIdTerminal TopCat.isLocalHomeomorph A.left)) ≪≫
    MorphismProperty.Over.isoMk (Iso.refl _) (by
      change 𝟙 A.left ≫ A.hom = 𝟙 A.left ≫ A.hom
      rfl)

/-- Evaluation on a local homeomorphism agrees with ordinary sections of its restricted sheaf. -/
def localHomeomorphSectionsIso {T : TopCat.{u}} (A : T.LocalHomeomorphOver)
    (R : Type u) [CommRing R] :
    (TopCat.LocalHomeomorphOver.opensSheafEquiv T (ModuleCat.{u} R)).functor ⋙
        (sheafSections (TopCat.LocalHomeomorphOver.topology T) (ModuleCat.{u} R)).obj (op A) ≅
      TopCat.LocalHomeomorphOver.restriction A.hom A.prop R ⋙
        Langlands.Sheaf.CompactSupport.globalSections (X := A.left) (R := R) := by
  let E := TopCat.LocalHomeomorphOver.opensSheafEquiv T (ModuleCat.{u} R)
  let Γ := sheafSections (TopCat.LocalHomeomorphOver.topology T) (ModuleCat.{u} R)
  exact Functor.isoWhiskerLeft E.functor (Γ.mapIso (postTopIso A).op) ≪≫
    NatIso.ofComponents (fun S => Iso.refl _) (by intros; rfl)

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]

set_option hygiene false in
local notation "J" => X.left.smallEtaleTopology
set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R

/-- Evaluate the direct image on the specified small étale object. -/
abbrev sectionsOnEtaleObject (U : X.left.Etale) :
    TopologicalDerivedSections.ModuleSheaf (complexPoints X) R ⥤ Mod :=
  directImage X R ⋙ (sheafSections J Mod).obj (op U)

instance (U : X.left.Etale) : (sectionsOnEtaleObject X R U).Additive := by
  have : PreservesFiniteLimits (sectionsOnEtaleObject X R U) :=
    inferInstanceAs (PreservesFiniteLimits (directImage X R ⋙ sheafToPresheaf J Mod ⋙
      (evaluation X.left.Etaleᵒᵖ Mod).obj (op U)))
  exact Functor.additive_of_preserves_binary_products (sectionsOnEtaleObject X R U)

/-- Restriction of coefficients to the complex points of the small étale object. -/
def restrictToEtaleObject (U : X.left.Etale) :
    TopologicalDerivedSections.ModuleSheaf (complexPoints X) R ⥤
      TopologicalDerivedSections.ModuleSheaf ((classicalSiteMap X).obj U).left R :=
  let A := (classicalSiteMap X).obj U
  TopCat.LocalHomeomorphOver.restriction A.hom A.prop R

/-- Taking sections of the direct image over an étale object is taking classical sections
with the coefficients restricted to the complex points of that object. -/
def sectionsOnEtaleObjectIso (U : X.left.Etale) :
    sectionsOnEtaleObject X R U ≅ restrictToEtaleObject X R U ⋙
      Langlands.Sheaf.CompactSupport.globalSections (X := ((classicalSiteMap X).obj U).left)
        (R := R) :=
  localHomeomorphSectionsIso ((classicalSiteMap X).obj U) R

/-- Derived sections over an étale object agree with ordinary cohomology of its complex points. -/
def cohomologyOnEtaleObjectIso (U : X.left.Etale) (q : ℕ) :
    (sectionsOnEtaleObject X R U).rightDerived q ≅ restrictToEtaleObject X R U ⋙
      TopologicalDerivedSections.ordinaryCohomology ((classicalSiteMap X).obj U).left R q := by
  let A := (classicalSiteMap X).obj U
  let L := TopCat.LocalHomeomorphOver.restriction A.hom A.prop R
  let Γ := Langlands.Sheaf.CompactSupport.globalSections (X := A.left) (R := R)
  let H := sectionsOnEtaleObject X R U
  exact (Functor.rightUnitor (H.rightDerived q)).symm ≪≫
    DerivedComparison.rightDerivedCompIso H (𝟭 _) L Γ
      (Functor.rightUnitor H ≪≫ sectionsOnEtaleObjectIso X R U) q

/-- The identity object of the small étale site. -/
def identityEtaleObject (Y : Scheme) : Y.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 Y) inferInstance

/-- Evaluation at the identity étale object computes ordinary global sections. -/
def sectionsOnIdentityEtaleObjectIso :
    sectionsOnEtaleObject X R (identityEtaleObject X.left) ≅
      Langlands.Sheaf.CompactSupport.globalSections (X := complexPoints X) (R := R) := by
  let e : identityEtaleObject X.left ≅ ⊤_ X.left.Etale :=
    (MorphismProperty.Over.mkIdTerminal (@Etale) X.left).uniqueUpToIso terminalIsTerminal
  exact Functor.isoWhiskerLeft (directImage X R)
    ((sheafSections X.left.smallEtaleTopology (ModuleCat.{0} R)).mapIso e.symm.op ≪≫
      (sectionsIso X.left R).symm) ≪≫
    directImageSectionsIso X R

/-- Derived section evaluation at the identity étale object computes ordinary cohomology. -/
def cohomologyOnIdentityEtaleObjectIso (q : ℕ) :
    (sectionsOnEtaleObject X R (identityEtaleObject X.left)).rightDerived q ≅
      TopologicalDerivedSections.ordinaryCohomology (complexPoints X) R q := by
  let H := sectionsOnEtaleObject X R (identityEtaleObject X.left)
  let Γ := Langlands.Sheaf.CompactSupport.globalSections (X := complexPoints X) (R := R)
  exact (Functor.rightUnitor (H.rightDerived q)).symm ≪≫
    DerivedComparison.rightDerivedCompIso H (𝟭 _) (𝟭 _) Γ
      (Functor.rightUnitor H ≪≫ sectionsOnIdentityEtaleObjectIso X R ≪≫
        (Functor.leftUnitor Γ).symm) q ≪≫
    Functor.leftUnitor _

/-- The spatial restriction on sections over small étale objects. -/
def sectionsOnEtaleObjectMap {U V : X.left.Etale} (f : V ⟶ U) :
    sectionsOnEtaleObject X R U ⟶ sectionsOnEtaleObject X R V :=
  Functor.whiskerLeft (directImage X R) ((sheafSections J Mod).map f.op)

@[simp]
theorem sectionsOnEtaleObjectMap_id (U : X.left.Etale) :
    sectionsOnEtaleObjectMap X R (𝟙 U) = 𝟙 _ := by
  simp [sectionsOnEtaleObjectMap]

theorem sectionsOnEtaleObjectMap_comp {U V W : X.left.Etale} (f : W ⟶ V) (g : V ⟶ U) :
    sectionsOnEtaleObjectMap X R (f ≫ g) =
      sectionsOnEtaleObjectMap X R g ≫ sectionsOnEtaleObjectMap X R f := by
  simp only [sectionsOnEtaleObjectMap, op_comp, Functor.map_comp, Functor.whiskerLeft_comp]

/-- The presheaf of derived sections on étale objects, with classical coefficients. -/
def derivedSectionsOnEtaleObjects
    (F : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) (q : ℕ) :
    X.left.Etaleᵒᵖ ⥤ Mod where
  obj U := ((sectionsOnEtaleObject X R U.unop).rightDerived q).obj F
  map f := (NatTrans.rightDerived (sectionsOnEtaleObjectMap X R f.unop) q).app F
  map_id U := by simp
  map_comp f g := by simp [unop_comp, sectionsOnEtaleObjectMap_comp, NatTrans.rightDerived_comp]

/-- Presheaf homology evaluated on an étale object computes derived sections there. -/
def higherDirectImagePresheafEvaluationIso
    (F : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R)
    (q : ℕ) (U : X.left.Etale) :
    (higherDirectImagePresheaf X R F q).obj (op U) ≅
      ((sectionsOnEtaleObject X R U).rightDerived q).obj F :=
  (((directImagePresheafResolution X R F).sc q).mapHomologyIso
    ((evaluation X.left.Etaleᵒᵖ Mod).obj (op U))).symm ≪≫
    ((injectiveResolution F).isoRightDerivedObj (sectionsOnEtaleObject X R U) q).symm

/-- The presheaf homology maps are the actual derived spatial restriction maps. -/
@[reassoc]
theorem higherDirectImagePresheafEvaluationIso_naturality
    (F : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) (q : ℕ)
    {U V : X.left.Etale} (f : V ⟶ U) :
    (higherDirectImagePresheaf X R F q).map f.op ≫
        (higherDirectImagePresheafEvaluationIso X R F q V).hom =
      (higherDirectImagePresheafEvaluationIso X R F q U).hom ≫
        (NatTrans.rightDerived (sectionsOnEtaleObjectMap X R f) q).app F := by
  let I := injectiveResolution F
  let S := (directImagePresheafResolution X R F).sc q
  let τ := (evaluation X.left.Etaleᵒᵖ Mod).map f.op
  let H := fun U => I.isoRightDerivedObj (sectionsOnEtaleObject X R U) q
  let e := fun U => S.mapHomologyIso ((evaluation X.left.Etaleᵒᵖ Mod).obj (op U))
  change τ.app S.homology ≫ ((e V).inv ≫ (H V).inv) =
      ((e U).inv ≫ (H U).inv) ≫
        (NatTrans.rightDerived (sectionsOnEtaleObjectMap X R f) q).app F
  rw [NatTrans.app_homology τ S,
    InjectiveResolution.rightDerived_app_eq (sectionsOnEtaleObjectMap X R f) I q]
  dsimp only [e, H]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc] <;> rfl

/-- The derived sections presheaf is the presheaf computing higher classical direct image
before sheafification. -/
def higherDirectImagePresheafIsoDerivedSections
    (F : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) (q : ℕ) :
    higherDirectImagePresheaf X R F q ≅ derivedSectionsOnEtaleObjects X R F q :=
  NatIso.ofComponents (fun U => higherDirectImagePresheafEvaluationIso X R F q U.unop)
    (fun f => higherDirectImagePresheafEvaluationIso_naturality X R F q f.unop)

end Langlands.Cohomology.ArtinComparison
