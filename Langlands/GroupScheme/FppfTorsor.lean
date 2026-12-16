import Langlands.GroupScheme.TorsorCocycle
import Langlands.CategoryTheory.MonoidalActionMap
import Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.CategoryTheory.Groupoid

/-! # The groupoid of scheme torsors with fppf structure map -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.MonoidalActionMap

namespace Langlands.GroupScheme

variable {S T : Scheme.{u}}

/-- A scheme over `S` with a left group action, fppf projection and invertible shear. -/
structure FppfTorsor (G : GroupScheme S) where
  X : Over S
  [action : ModObj G.X X]
  flat : Flat X.hom
  lfp : LocallyOfFinitePresentation X.hom
  surjective : Surjective X.hom
  isIso_leftSMul : IsIso (ModObj.leftSMul G.X X)

namespace FppfTorsor

attribute [instance] action flat lfp surjective isIso_leftSMul

variable {G : GroupScheme S} (P Q : FppfTorsor G)

/-- Two points on the same test differ by a unique left translate. -/
theorem simplyTransitive {Z : Over S} (x y : Z ⟶ P.X) :
    ∃! g : Z ⟶ G.X, g • x = y :=
  ModObj.isIso_leftSMul_iff.mp P.isIso_leftSMul Z x y

/-- Right action convention obtained by inversion. -/
def actRight {Z : Over S} (x : Z ⟶ P.X) (g : Z ⟶ G.X) := g⁻¹ • x

@[simp] lemma actRight_one {Z : Over S} (x : Z ⟶ P.X) : P.actRight x 1 = x := by
  simp [actRight]

lemma actRight_mul {Z : Over S} (x : Z ⟶ P.X) (g h : Z ⟶ G.X) :
    P.actRight x (g * h) = P.actRight (P.actRight x g) h := by
  simp only [actRight, mul_inv_rev, mul_smul]

lemma actRight_natural {Z W : Over S} (t : W ⟶ Z) (x : Z ⟶ P.X) (g : Z ⟶ G.X) :
    t ≫ P.actRight x g = P.actRight (t ≫ x) (t ≫ g) := by
  rw [actRight, ModObj.comp_smul, GrpObj.comp_inv, actRight]

/-- Equivariant maps to a scheme with left action. -/
@[ext] structure EquivariantMap (Y : Over S) [ModObj G.X Y] where
  hom : P.X ⟶ Y
  equivariant : ∀ {Z : Over S} (g : Z ⟶ G.X) (x : Z ⟶ P.X),
    (g • x) ≫ hom = g • (x ≫ hom)

/-- The arrows retain the underlying equivariant scheme isomorphisms. -/
@[ext] structure Hom where
  iso : P.X ≅ Q.X
  equivariant : ∀ {Z : Over S} (g : Z ⟶ G.X) (x : Z ⟶ P.X),
    (g • x) ≫ iso.hom = g • (x ≫ iso.hom)

variable {P Q}

/-- Testing equivariance on the product projections recovers the internal diagram. -/
theorem isModHom_of_equivariant {X Y : Over S} [ModObj G.X X] [ModObj G.X Y]
    (f : X ⟶ Y) (h : ∀ {Z : Over S} (g : Z ⟶ G.X) (x : Z ⟶ X),
      (g • x) ≫ f = g • (x ≫ f)) : IsModHom G.X f where
  smul_hom := by
    have e := h (fst G.X X) (snd G.X X)
    rw [CategoryTheory.Hom.smul_def, CategoryTheory.Hom.smul_def,
      ← lift_whiskerLeft, lift_fst_snd, Category.id_comp, Category.id_comp] at e
    exact e

instance EquivariantMap.isModHom {Y : Over S} [ModObj G.X Y] (f : P.EquivariantMap Y) :
    IsModHom G.X f.hom :=
  isModHom_of_equivariant f.hom f.equivariant

instance Hom.isModHom (e : Hom P Q) : IsModHom G.X e.iso.hom :=
  isModHom_of_equivariant e.iso.hom e.equivariant

def Hom.symm (e : Hom P Q) : Hom Q P where
  iso := e.iso.symm
  equivariant g x := by
    apply (cancel_mono e.iso.hom).mp
    simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, e.equivariant]

instance : Groupoid (FppfTorsor G) where
  Hom := Hom
  id P := ⟨Iso.refl P.X, by simp⟩
  comp f g := ⟨f.iso ≪≫ g.iso, by
    intro Z m x
    simp only [Iso.trans_hom, ← Category.assoc, f.equivariant, g.equivariant]⟩
  inv f := f.symm
  id_comp f := by apply Hom.ext; simp
  comp_id f := by apply Hom.ext; simp
  assoc f g h := by apply Hom.ext; ext; simp
  inv_comp f := by apply Hom.ext; simp [Hom.symm]
  comp_inv f := by apply Hom.ext; simp [Hom.symm]

variable (P)

/-- Arbitrary pullback with the induced action of the base-changed group. -/
def pullback (b : T ⟶ S) : FppfTorsor ((baseChange b).obj G) where
  X := (Over.pullback b).obj P.X
  action := mappedModObj (Over.pullback b) G.X P.X
  flat := inferInstanceAs (Flat (Limits.pullback.snd P.X.hom b))
  lfp := inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.snd P.X.hom b))
  surjective := inferInstanceAs (Surjective (Limits.pullback.snd P.X.hom b))
  isIso_leftSMul := isIso_mapped_leftSMul (Over.pullback b) G.X P.X

attribute [local instance] mappedModObj in
theorem isModHom_pullback (b : T ⟶ S) {X Y : Over S} [ModObj G.X X] [ModObj G.X Y]
    (f : X ⟶ Y) [IsModHom G.X f] :
    IsModHom ((Over.pullback b).obj G.X) ((Over.pullback b).map f) := by
  let F := Over.pullback b
  constructor
  change (Functor.LaxMonoidal.μ F G.X X ≫ F.map γ[G.X, X]) ≫ F.map f =
    F.obj G.X ◁ F.map f ≫ Functor.LaxMonoidal.μ F G.X Y ≫ F.map γ[G.X, Y]
  rw [Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp,
    ← F.map_comp, IsModHom.smul_hom]
  rfl

variable {P}

/-- Base change acts on equivariant isomorphisms by pulling back their two maps. -/
def Hom.pullback (e : Hom P Q) (b : T ⟶ S) : Hom (P.pullback b) (Q.pullback b) where
  iso := (Over.pullback b).mapIso e.iso
  equivariant g x := by
    let f : (P.pullback b).X ⟶ (Q.pullback b).X := (Over.pullback b).map e.iso.hom
    have : IsModHom ((baseChange b).obj G).X f :=
      isModHom_pullback (G := G) b e.iso.hom
    exact IsModHom.map_smul f g x

/-- Restriction of torsors on objects and arrows. -/
def pullbackFunctor (G : GroupScheme S) (b : T ⟶ S) :
    FppfTorsor G ⥤ FppfTorsor ((baseChange b).obj G) where
  obj P := P.pullback b
  map e := Hom.pullback e b
  map_id P := by apply Hom.ext; exact (Over.pullback b).mapIso_refl _
  map_comp e f := by apply Hom.ext; exact (Over.pullback b).mapIso_trans _ _

variable (P)

/-- The projection is affine whenever the group is affine. -/
theorem affine [IsAffineHom G.X.hom] : IsAffineHom P.X.hom := by
  have h : (ModObj.leftSMul G.X P.X).left ≫ Limits.pullback.snd P.X.hom P.X.hom =
      Limits.pullback.snd G.X.hom P.X.hom :=
    congrArg CommaMorphism.left (ModObj.leftSMul_snd (M := G.X) (X := P.X))
  have : IsIso (ModObj.leftSMul G.X P.X).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (ModObj.leftSMul G.X P.X)))
  have : IsZariskiLocalAtTarget @IsAffineHom.{u} := by
    set_option backward.isDefEq.respectTransparency false in infer_instance
  have : MorphismProperty.DescendsAlong (@IsAffineHom.{u})
      (@Surjective.{u} ⊓ @Flat.{u} ⊓ @LocallyOfFinitePresentation.{u}) :=
    instDescendsAlongSchemeMinMorphismPropertySurjectiveFlatLocallyOfFinitePresentationOfQuasiCompactOfIsZariskiLocalAtTarget
      @IsAffineHom
  apply MorphismProperty.of_pullback_snd_of_descendsAlong (P := @IsAffineHom)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) (f := P.X.hom) (g := P.X.hom)
    ⟨⟨P.surjective, P.flat⟩, P.lfp⟩
  rw [← IsIso.inv_hom_id_assoc (ModObj.leftSMul G.X P.X).left
    (Limits.pullback.snd P.X.hom P.X.hom), h]
  have : IsAffineHom (Limits.pullback.snd G.X.hom P.X.hom) := by
    set_option backward.isDefEq.respectTransparency false in
      exact MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›
  infer_instance

end FppfTorsor
end Langlands.GroupScheme
