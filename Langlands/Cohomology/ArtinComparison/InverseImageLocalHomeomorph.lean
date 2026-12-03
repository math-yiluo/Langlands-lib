import Langlands.Cohomology.ArtinComparison.InverseImage
import Langlands.Geometry.EtaleGodement
import Langlands.Topology.LocalHomeomorphPoints
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Sites.Point.Comap

/-! # Classical inverse image on the local-homeomorphism site -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Langlands.Cohomology.ArtinComparison

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom]

set_option hygiene false in
local notation "J" => X.left.smallEtaleTopology
set_option hygiene false in
local notation "S" => TopCat.LocalHomeomorphOver.topology (complexPoints X)
set_option hygiene false in
local notation "F" => classicalSiteMap X

private instance (p : (S).Point.{0}) : InitiallySmall.{0} (F ⋙ p.fiber).Elements := by
  let E := Scheme.AffineEtale.Spec X.left
  apply initiallySmall_of_essentiallySmall_weakly_initial_objectProperty
    (Functor.Elements.precomp E (F ⋙ p.fiber)).essImage
  intro e
  obtain ⟨Y, _, ⟨V, f, g, ⟨B, a, b, hab⟩, rfl⟩, y, hy⟩ := p.jointly_surjective _
    ((classicalSiteMap_coverPreserving X).cover_preserve
      (Functor.is_cover_of_isCoverDense E J e.obj)) e.val
  let z := p.fiber.map ((F).map a) (p.fiber.map g y)
  refine ⟨(F ⋙ p.fiber).elementsMk (E.obj B) z,
    ⟨(E ⋙ F ⋙ p.fiber).elementsMk B z, ⟨Iso.refl _⟩⟩,
    ⟨Functor.Elements.homMk b ?_⟩⟩
  simpa only [z, ← hab, Functor.comp_map, Functor.map_comp, ConcreteCategory.comp_apply]
    using hy

variable (R : Type) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R
set_option hygiene false in
local notation "Eopen" => TopCat.LocalHomeomorphOver.opensSheafEquiv (complexPoints X) Mod
set_option hygiene false in
local notation "push" => (F).sheafPushforwardContinuous Mod J S

/-- The classical adjunction with sheaves on local homeomorphisms as the classical side. -/
def inverseImageLocalHomeomorphAdjunction :
    (inverseImage X R ⋙ (Eopen).functor) ⊣ push :=
  ((adjunction X R).comp (Eopen).toAdjunction).ofNatIsoRight
    ((Functor.associator (Eopen).inverse (Eopen).functor push).symm ≪≫
      Functor.isoWhiskerRight (Eopen).counitIso push ≪≫ (push).leftUnitor)

instance : (push).IsRightAdjoint := (inverseImageLocalHomeomorphAdjunction X R).isRightAdjoint

set_option hygiene false in
local notation "pull" => (F).sheafPullback Mod J S

/-- The full-site pullback agrees with the inverse image constructed using affine restriction. -/
def inverseImageLocalHomeomorphIso : inverseImage X R ⋙ (Eopen).functor ≅ pull :=
  (inverseImageLocalHomeomorphAdjunction X R).leftAdjointUniq
    ((F).sheafAdjunctionContinuous Mod J S)

private theorem pull_preservesFiniteLimits : PreservesFiniteLimits pull := by
  refine ⟨fun I _ _ => ⟨fun {D} => ?_⟩⟩
  have : IsIso (limit.post D pull) := by
    have : (forget Mod).IsCorepresentable :=
      (Langlands.Geometry.EtaleGodement.moduleForgetCorepresentable R).isCorepresentable
    have : (S).HasSheafCompose (forget Mod) :=
      inferInstance
    let conservative := TopCat.LocalHomeomorphOver.isConservativeFamilyOfPoints (complexPoints X)
    apply ((conservative.jointlyReflectIsomorphisms Mod).isIso_iff (limit.post D pull)).mpr
    intro p
    let H := p.obj.sheafFiber (A := Mod)
    have : PreservesFiniteLimits (pull ⋙ H) :=
      preservesFiniteLimits_of_natIso
        (p.obj.sheafFiberComapIso F (classicalSiteMap_coverPreserving X) Mod)
    have : IsIso (H.map (limit.post D pull) ≫ limit.post (D ⋙ pull) H) := by
      rw [limit.post_post]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (limit.post (D ⋙ pull) H)
  exact preservesLimit_of_isIso_post pull D

/-- The extension of classical inverse image to the local-homeomorphism site preserves
finite limits. -/
theorem inverseImageLocalHomeomorph_preservesFiniteLimits :
    PreservesFiniteLimits (inverseImage X R ⋙ (Eopen).functor) := by
  have : PreservesFiniteLimits pull := pull_preservesFiniteLimits X R
  exact preservesFiniteLimits_of_natIso (inverseImageLocalHomeomorphIso X R).symm

private theorem inverseImageOrdinary_preservesFiniteLimits :
    PreservesFiniteLimits (inverseImage X R) := by
  have : PreservesFiniteLimits pull := pull_preservesFiniteLimits X R
  have : PreservesLimitsOfSize.{0, 0} (Eopen).inverse :=
    (Eopen).toAdjunction.rightAdjoint_preservesLimits
  have h : PreservesFiniteLimits (pull ⋙ (Eopen).inverse) :=
    comp_preservesFiniteLimits pull (Eopen).inverse
  let e : (pull ⋙ (Eopen).inverse) ≅ inverseImage X R :=
    Functor.isoWhiskerRight (inverseImageLocalHomeomorphIso X R).symm (Eopen).inverse ≪≫
    Functor.associator (inverseImage X R) (Eopen).functor (Eopen).inverse ≪≫
    Functor.isoWhiskerLeft (inverseImage X R) (Eopen).unitIso.symm ≪≫
    (inverseImage X R).rightUnitor
  exact @preservesFiniteLimits_of_natIso _ _ _ _ _ _ e h

/-- Classical inverse image as an exact functor of module sheaves. -/
def inverseImageExactFunctor : Sheaf J Mod ⥤ₑ TopCat.Sheaf Mod (complexPoints X) := by
  have : PreservesFiniteLimits (inverseImage X R) := inverseImageOrdinary_preservesFiniteLimits X R
  exact ExactFunctor.of (inverseImage X R)

end Langlands.Cohomology.ArtinComparison
