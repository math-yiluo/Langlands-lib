import Langlands.AlgebraicGeometry.Stacks.AlgebraicStack
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

/-! # Representability of morphisms of stacks -/

universe u

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck
open CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Stacks

variable {S : Scheme.{u}} {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
  (α : Pseudofunctor.StrongTrans F G) {T : Over S} (η : G.obj (.mk (op T)))

/-- Over `Z ⟶ T`, an object and a comparison of its image with the restriction
of `η`. The fibre component of `arrow` is invertible for stacks in groupoids. -/
structure FramedObject (Z : Over T) where
  obj : F.obj (.mk (op Z.left))
  arrow : (Pseudofunctor.CoGrothendieck.map α).obj ⟨Z.left, obj⟩ ⟶ ⟨T, η⟩
  over : arrow.base = Z.hom

namespace FramedObject

variable {α η} {Z W V : Over T}

/-- The object of the source category of points underlying a framed object. -/
abbrev source (x : FramedObject α η Z) : ∫ᶜ F := ⟨Z.left, x.obj⟩

/-- Vertical arrows compatible with the comparisons to `η`. -/
def Related (x y : FramedObject α η Z) : Prop :=
  ∃ f : x.source ⟶ y.source, f.base = 𝟙 Z.left ∧
    (Pseudofunctor.CoGrothendieck.map α).map f ≫ y.arrow = x.arrow

/-- Restrict by composing the comparison with the image of a cartesian lift. -/
def restrict (x : FramedObject α η Z) (q : W ⟶ Z) : FramedObject α η W where
  obj := (F.map q.left.op.toLoc).toFunctor.obj x.obj
  arrow := (Pseudofunctor.CoGrothendieck.map α).map (cartesianLift x.obj q.left) ≫ x.arrow
  over := by
    change q.left ≫ x.arrow.base = W.hom
    rw [x.over, Over.w]

/-- Any arrow over `q` compatible with the framings identifies the source with
an object in the class of the chosen restriction. -/
lemma related_restrict (x : FramedObject α η Z) (y : FramedObject α η W) (q : W ⟶ Z)
    (f : y.source ⟶ x.source) (hf : f.base = q.left)
    (he : (Pseudofunctor.CoGrothendieck.map α).map f ≫ x.arrow = y.arrow) :
    Related y (x.restrict q) := by
  have hc := isStronglyCartesian_homCartesianLift x.obj q.left
  have hl : (Pseudofunctor.CoGrothendieck.forget F).IsHomLift q.left f := by
    rw [← hf]
    exact IsHomLift.map _ _
  obtain ⟨k, ⟨hk, hkf⟩, _⟩ := Functor.IsStronglyCartesian.universal_property
    (Pseudofunctor.CoGrothendieck.forget F) q.left (cartesianLift x.obj q.left)
      (𝟙 W.left) q.left (Category.id_comp _).symm f
  refine ⟨k, (IsHomLift.eq_of_isHomLift
    (Pseudofunctor.CoGrothendieck.forget F) (a := y.source)
    (b := domainCartesianLift x.obj q.left) (𝟙 W.left) k).symm, ?_⟩
  change _ ≫ (Pseudofunctor.CoGrothendieck.map α).map (cartesianLift x.obj q.left) ≫ x.arrow = _
  rw [← Category.assoc, ← Functor.map_comp, hkf, he]

lemma Related.restrict {x y : FramedObject α η Z} (h : Related x y) (q : W ⟶ Z) :
    Related (x.restrict q) (y.restrict q) := by
  obtain ⟨f, hf, he⟩ := h
  apply related_restrict _ _ q (cartesianLift x.obj q.left ≫ f)
  · change q.left ≫ f.base = q.left
    rw [hf, Category.comp_id]
  · rw [Functor.map_comp, Category.assoc, he]
    rfl

lemma related_id (x : FramedObject α η Z) : Related x (x.restrict (𝟙 Z)) := by
  apply related_restrict _ _ _ (𝟙 x.source) rfl
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

lemma related_comp (x : FramedObject α η Z) (q : W ⟶ Z) (r : V ⟶ W) :
    Related ((x.restrict q).restrict r) (x.restrict (r ≫ q)) := by
  apply related_restrict _ _ _
    (cartesianLift (x.restrict q).obj r.left ≫ cartesianLift x.obj q.left) rfl
  rw [Functor.map_comp, Category.assoc]
  rfl

end FramedObject

/-- The presheaf of classes of framed objects on the slice of the category of tests. -/
def framedPresheaf : (Over T)ᵒᵖ ⥤ Type (u + 1) where
  obj Z := Quot (FramedObject.Related (α := α) (η := η) (Z := Z.unop))
  map q := ↾(Quot.map (fun x => x.restrict q.unop) (fun _ _ h => h.restrict q.unop))
  map_id Z := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Quot.inductionOn x fun x => (Quot.sound x.related_id).symm
  map_comp q r := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Quot.inductionOn x fun x => (Quot.sound (x.related_comp q.unop r.unop)).symm

/-- Isomorphism classes of the two-fibre over a point, on schemes over its base. -/
def morphismFiber : AlgebraicSpace.Presheaf T.left :=
  T.iteratedSliceBackward.op ⋙ framedPresheaf α η

/-- Faithfulness excludes nontrivial relative automorphisms, which are invisible
after passing to classes of framed objects. -/
def RepresentableBySchemes : Prop :=
  (∀ U : Over S, (α.app (.mk (op U))).toFunctor.Faithful) ∧
    ∀ (U : Over S) (x : G.obj (.mk (op U))), SchemeModel (morphismFiber α x)

/-- The algebraic space version of representability of a stack morphism. -/
def RepresentableBySpaces : Prop :=
  (∀ U : Over S, (α.app (.mk (op U))).toFunctor.Faithful) ∧
    ∀ (U : Over S) (x : G.obj (.mk (op U))), SpaceModel (morphismFiber α x)

lemma RepresentableBySchemes.bySpaces (h : RepresentableBySchemes α) :
    RepresentableBySpaces α := ⟨h.1, fun U x => (h.2 U x).spaceModel⟩

/-- Test a morphism property on étale scheme charts of the algebraic space
fibres. For example `P` can be smoothness or étaleness. -/
def HasRepresentableProperty (P : MorphismProperty Scheme.{u}) : Prop :=
  (∀ U : Over S, (α.app (.mk (op U))).toFunctor.Faithful) ∧
    ∀ (U : Over S) (x : G.obj (.mk (op U))), ∃ A : AlgebraicSpace U.left,
      Nonempty (A.presheaf ≅ morphismFiber α x) ∧ AlgebraicSpace.HasAtlasProperty P A

lemma HasRepresentableProperty.bySpaces {P : MorphismProperty Scheme.{u}}
    (h : HasRepresentableProperty α P) : RepresentableBySpaces α := by
  refine ⟨h.1, fun U x => ?_⟩
  obtain ⟨A, e, _⟩ := h.2 U x
  exact ⟨A, e⟩

lemma HasRepresentableProperty.mono {P Q : MorphismProperty Scheme.{u}}
    (h : HasRepresentableProperty α P) (hp : P ≤ Q) : HasRepresentableProperty α Q := by
  refine ⟨h.1, fun U x => ?_⟩
  obtain ⟨A, e, ha⟩ := h.2 U x
  exact ⟨A, e, ha.mono hp⟩

end Langlands.AlgebraicGeometry.Stacks
