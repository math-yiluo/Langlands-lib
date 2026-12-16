import Langlands.GroupScheme.ConstantFinite

/-! # Pulling back constant finite groups and their actions -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.MonoidalActionMap

namespace Langlands.GroupScheme.ConstantFinite

set_option backward.isDefEq.respectTransparency false

variable {S T X : Scheme.{u}} {G : Type v} [Finite G] (b : T ⟶ S)

/-- The two coproduct presentations of the underlying scheme of the pullback. -/
def schemeIso (G : Type v) [Finite G] :
    (space T G).left ≅ pullback (space S G).hom b :=
  (sectionsColimit T G).coconePointUniqueUpToIso (componentsColimit (Over.mk b) G)

@[reassoc]
lemma sectionHom_schemeIso (g : G) : sectionHom T g ≫ (schemeIso b G).hom =
    (component (Over.mk b) g).left :=
  (sectionsColimit T G).comp_coconePointUniqueUpToIso_hom
    (componentsColimit (Over.mk b) G) ⟨g⟩

/-- The constant scheme over `T` identifies with the scheme pulled back from `S`. -/
def spaceIso (G : Type v) [Finite G] : space T G ≅ (Over.pullback b).obj (space S G) :=
  Over.isoMk (schemeIso b G) (by
    apply Cofan.IsColimit.hom_ext (sectionsColimit T G)
    intro g
    change sectionHom T g ≫ (schemeIso b G).hom ≫ pullback.snd _ _ =
      sectionHom T g ≫ (space T G).hom
    rw [sectionHom_schemeIso_assoc, sectionHom_hom]
    exact pullback.lift_snd (b ≫ sectionHom S g) (𝟙 T) (by simp))

/-- The comparison sends each constant point to its actual pullback. -/
lemma point_spaceIso (Y : Over S) (g : G) :
    point ((Over.pullback b).obj Y) g ≫ (spaceIso b G).hom =
      (Over.pullback b).map (point Y g) := by
  apply Over.OverMorphism.ext
  change (pullback.snd Y.hom b ≫ sectionHom T g) ≫ (schemeIso b G).hom = _
  rw [Category.assoc, sectionHom_schemeIso]
  change pullback.snd Y.hom b ≫ pullback.lift (b ≫ sectionHom S g) (𝟙 T) (by simp) =
    pullback.lift (pullback.fst Y.hom b ≫ Y.hom ≫ sectionHom S g) (pullback.snd Y.hom b)
      (by simp [pullback.condition])
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc,
      ← pullback.condition, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.comp_id]

lemma unit_point_spaceIso (g : G) :
    point (𝟙_ (Over T)) g ≫ (spaceIso b G).hom =
      Functor.LaxMonoidal.ε (Over.pullback b) ≫ (Over.pullback b).map (point (𝟙_ (Over S)) g) := by
  rw [← point_spaceIso, comp_point_assoc]

/-- Pulling back a morphism specified on each summand commutes with extension. -/
lemma extend_pullback {Y Z : Over S} (a : G → (Y ⟶ Z)) :
    extend (fun g => (Over.pullback b).map (a g)) =
      (spaceIso b G).hom ▷ (Over.pullback b).obj Y ≫
        Functor.LaxMonoidal.μ (Over.pullback b) (space S G) Y ≫
          (Over.pullback b).map (extend a) := by
  let F := Over.pullback b
  apply component_ext
  intro g
  rw [lift_point_extend, Category.id_comp, lift_whiskerRight_assoc,
    point_spaceIso b Y, ← F.map_id Y, Functor.Monoidal.lift_μ_assoc, ← F.map_comp,
    lift_point_extend, Category.id_comp]

variable [Group G]

/-- The canonical isomorphism of group schemes under any change of base. -/
def groupIso (G : Type v) [Group G] [Finite G] :
    group T G ≅ (baseChange b).obj (group S G) := by
  refine Grp.mkIso (spaceIso b G) (unit_point_spaceIso b 1) ?_
  let F := Over.pullback b
  change product T G ≫ (spaceIso b G).hom =
    ((spaceIso b G).hom ⊗ₘ (spaceIso b G).hom) ≫
      Functor.LaxMonoidal.μ F (space S G) (space S G) ≫ F.map (product S G)
  apply component_ext
  intro g
  apply point_ext
  intro h
  have e : point (𝟙_ (Over T)) h ≫ lift (point (space T G) g) (𝟙 (space T G)) =
      lift (point _ g) (point _ h) := by rw [comp_lift, comp_point, Category.comp_id]
  simp only [← Category.assoc (point (𝟙_ (Over T)) h) (lift _ _) _, e]
  rw [point_product_assoc, lift_map_assoc, unit_point_spaceIso, unit_point_spaceIso,
    unit_point_spaceIso]
  rw [← comp_lift, Category.assoc, Functor.Monoidal.lift_μ_assoc, ← F.map_comp,
    point_product]

lemma point_groupIso (Y : Over S) (g : G) :
    point ((Over.pullback b).obj Y) g ≫ (groupIso b G).hom.hom.hom =
      (Over.pullback b).map (point Y g) := point_spaceIso b Y g

namespace Action

variable {f : X ⟶ S} (A : Action G f)

omit [Finite G] in
/-- Pull back each of the original translations. -/
def pullbackAction (b : T ⟶ S) : Action G (pullback.snd f b) where
  a g := ((Over.pullback b).map (A.translate g)).left
  comm g := Over.w ((Over.pullback b).map (A.translate g))
  one := by rw [A.translate_one, CategoryTheory.Functor.map_id]; rfl
  mul g h := by rw [A.translate_mul, CategoryTheory.Functor.map_comp]; rfl

omit [Finite G] in
lemma pullbackAction_translate (b : T ⟶ S) (g : G) :
    (A.pullbackAction b).translate g = (Over.pullback b).map (A.translate g) := rfl

/-- The two internal actions agree via the group isomorphism, with the same acted-on object. -/
theorem pullbackAction_smul (b : T ⟶ S) :
    letI := A.modObj
    letI := (A.pullbackAction b).modObj
    letI := mappedModObj (Over.pullback b) (group S G).X (Over.mk f)
    γ[(group T G).X, Over.mk (pullback.snd f b)] =
      (groupIso b G).hom.hom.hom ▷ (Over.pullback b).obj (Over.mk f) ≫
        γ[(Over.pullback b).obj (group S G).X, (Over.pullback b).obj (Over.mk f)] :=
  extend_pullback b A.translate

end Action

end Langlands.GroupScheme.ConstantFinite
