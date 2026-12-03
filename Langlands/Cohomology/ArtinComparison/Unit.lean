import Langlands.Cohomology.ArtinComparison.ComplexPointsConservative
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # The unit of the classical inverse image adjunction -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Langlands.Geometry.EtaleDerivedSections

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]

private instance : X.left.smallEtaleTopology.HasSheafCompose (forget (ModuleCat.{0} R)) := by
  have : PreservesLimitsOfSize.{0, 1} (forget (ModuleCat.{0} R)) :=
    (ModuleCat.adj R).rightAdjoint_preservesLimits
  exact hasSheafCompose_of_preservesLimitsOfSize _

/-- The classical inverse image is faithful because the complex geometric stalks detect maps. -/
instance inverseImage_faithful : (inverseImage X R).Faithful where
  map_injective {F G f g} h := by
    apply ((isConservative_complexEtalePoints X).jointlyFaithful (ModuleCat.{0} R)).map_injective
    rintro ⟨_, ⟨x⟩⟩
    let e := inverseImageStalkIso X R x
    apply (cancel_epi (e.hom.app F)).1
    rw [← e.hom.naturality f, ← e.hom.naturality g]
    exact congrArg (fun m => m ≫ e.hom.app G)
      (congrArg ((Opens.pointGrothendieckTopology x).sheafFiber (A := ModuleCat.{0} R)).map h)

/-- The classical inverse image reflects isomorphisms. -/
instance inverseImage_reflectsIsomorphisms : (inverseImage X R).ReflectsIsomorphisms where
  reflects f hf := by
    letI : IsIso ((inverseImage X R).map f) := hf
    apply (((isConservative_complexEtalePoints X).jointlyReflectIsomorphisms
      (ModuleCat.{0} R)).isIso_iff f).2
    rintro ⟨_, ⟨x⟩⟩
    apply (NatIso.isIso_map_iff (inverseImageStalkIso X R x) f).mp
    change IsIso ((Opens.pointGrothendieckTopology x).sheafFiber.map ((inverseImage X R).map f))
    infer_instance

/-- The classical comparison unit is monic on all étale module sheaves. -/
instance unit_app_mono (F : ModuleSheaf X.left R) : Mono ((adjunction X R).unit.app F) :=
  Adjunction.unit_mono_of_L_faithful (adjunction X R) F

/-- The unit of classical inverse image evaluated on an étale object. -/
def unitOnSections (F : ModuleSheaf X.left R) (U : X.left.Etale) :
    F.obj.obj (op U) ⟶ ((inverseImage X R ⋙ directImage X R).obj F).obj.obj (op U) :=
  ((adjunction X R).unit.app F).hom.app (op U)

/-- It suffices to lift sections of `directImage (inverseImage F)` étale-locally at
complex points to make the comparison unit invertible on `F`. -/
theorem isIso_unit_of_local_lift (F : ModuleSheaf X.left R)
    (h : ∀ (x : complexPoints X) (U : X.left.Etale) (z : (complexEtalePoint X x).fiber.obj U)
      (s : ((inverseImage X R ⋙ directImage X R).obj F).obj.obj (op U)),
      ∃ (V : X.left.Etale) (f : V ⟶ U) (v : (complexEtalePoint X x).fiber.obj V)
        (t : F.obj.obj (op V)),
        (complexEtalePoint X x).fiber.map f v = z ∧
          unitOnSections X R F V t =
            ((inverseImage X R ⋙ directImage X R).obj F).obj.map f.op s) :
    IsIso ((adjunction X R).unit.app F) := by
  let η := (adjunction X R).unit.app F
  apply (((isConservative_complexEtalePoints X).jointlyReflectIsomorphisms
    (ModuleCat.{0} R)).isIso_iff η).2
  rintro ⟨_, ⟨x⟩⟩
  let p := complexEtalePoint X x
  let L := p.sheafFiber (A := ModuleCat.{0} R)
  let P := ((inverseImage X R ⋙ directImage X R).obj F).obj
  change IsIso (L.map η)
  have : Epi (L.map η) := (ModuleCat.epi_iff_surjective _).mpr (by
    intro a
    obtain ⟨U, z, s, rfl⟩ := p.toPresheafFiber_jointly_surjective (P := P) a
    obtain ⟨V, f, v, t, hv, ht⟩ := h x U z s
    refine ⟨p.toPresheafFiber V v F.obj t, ?_⟩
    change p.presheafFiber.map η.hom (p.toPresheafFiber V v F.obj t) = _
    calc
      _ = p.toPresheafFiber V v P (unitOnSections X R F V t) :=
        ConcreteCategory.congr_hom (p.toPresheafFiber_naturality η.hom V v) t
      _ = p.toPresheafFiber U z P s := by
        rw [ht]
        have he := ConcreteCategory.congr_hom (p.toPresheafFiber_w f v P) s
        simpa only [ConcreteCategory.comp_apply, show p.fiber.map f v = z from hv] using he)
  exact Balanced.isIso_of_mono_of_epi (L.map η)

end Langlands.Cohomology.ArtinComparison
