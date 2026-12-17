import Langlands.AlgebraicGeometry.Stacks.PointFiberRepresentability
import Langlands.AlgebraicGeometry.AlgebraicSpace.StructuralAtlasGeometry
import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-! # Algebraic stacks on the big fppf site -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.AlgebraicGeometry.Stacks

variable {S : Scheme.{u}}

/-- A presheaf on the full scheme slice is represented by a scheme. -/
def SchemeModel (H : AlgebraicSpace.Presheaf S) : Prop :=
  ∃ U : Over S, Nonempty ((AlgebraicSpace.schemeYoneda S).obj U ≅ H)

/-- A presheaf on the full scheme slice is represented by an algebraic space. -/
def SpaceModel (H : AlgebraicSpace.Presheaf S) : Prop :=
  ∃ X : AlgebraicSpace S, Nonempty (X.presheaf ≅ H)

lemma SchemeModel.spaceModel {H : AlgebraicSpace.Presheaf S} (h : SchemeModel H) :
    SpaceModel H := by
  obtain ⟨U, i⟩ := h
  exact ⟨(AlgebraicSpace.schemeToSpace S).obj U, i⟩

variable (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1})

/-- Descent for the big fppf topology with groupoids in every fibre. -/
structure IsGroupoidStack : Prop where
  groupoids : ∀ T : Over S, IsGroupoid (F.obj (.mk (op T)))
  descent : F.IsStack (Scheme.fppfTopology.over S)

/-- For groupoid fibres these are the isomorphisms after every base change. -/
def diagonalFiber {T : Over S} (x y : F.obj (.mk (op T))) :
    AlgebraicSpace.Presheaf T.left :=
  T.iteratedSliceBackward.op ⋙ F.presheafHom x y

/-- Scheme representability of the diagonal tested on pairs over one scheme. -/
def HasSchemeDiagonal : Prop :=
  ∀ (T : Over S) (x y : F.obj (.mk (op T))), SchemeModel (diagonalFiber F x y)

/-- Representability of the diagonal by algebraic spaces. -/
def HasSpaceDiagonal : Prop :=
  ∀ (T : Over S) (x y : F.obj (.mk (op T))), SpaceModel (diagonalFiber F x y)

/-- A presentation by `ξ` tested over every scheme point. The projections of
étale surjective scheme charts of the point fibres are surjective and have `P`. -/
def IsPresentation (P : MorphismProperty Scheme.{u}) {U : Over S}
    (ξ : F.obj (.mk (op U))) : Prop :=
  ∀ (T : Over S) (η : F.obj (.mk (op T))), ∃ X : AlgebraicSpace T.left,
    Nonempty (X.presheaf ≅ pointFiberPresheaf F ξ η) ∧
    AlgebraicSpace.HasAtlasProperty (fun _ _ f => P f ∧ Surjective f) X

/-- An atlas from a scheme with representable point fibres in algebraic spaces. -/
def HasAtlas (P : MorphismProperty Scheme.{u}) : Prop :=
  ∃ (U : Over S) (ξ : F.obj (.mk (op U))), IsPresentation F P ξ

/-- An Artin stack, with no finiteness or separation condition imposed on the diagonal. -/
structure IsArtinStack : Prop extends IsGroupoidStack F where
  diagonal : HasSpaceDiagonal F
  atlas : HasAtlas F (@Smooth.{u})

/-- A stack with representable diagonal admitting a surjective étale atlas. -/
structure IsDeligneMumford : Prop extends IsGroupoidStack F where
  diagonal : HasSpaceDiagonal F
  atlas : HasAtlas F (@Etale.{u})

variable {F}

lemma HasSchemeDiagonal.hasSpaceDiagonal (h : HasSchemeDiagonal F) : HasSpaceDiagonal F :=
  fun T x y => (h T x y).spaceModel

/-- A scheme diagonal represents the entire point fibre by composing the
representation over the product with the projection onto the test. -/
lemma HasSchemeDiagonal.pointFiber [∀ A : Over S, IsGroupoid (F.obj (.mk (op A)))]
    (h : HasSchemeDiagonal F) {U T : Over S} (ξ : F.obj (.mk (op U)))
    (η : F.obj (.mk (op T))) : SchemeModel (pointFiberPresheaf F ξ η) := by
  obtain ⟨I, ⟨e⟩⟩ := h (U ⨯ T) ((F.map (prod.fst : U ⨯ T ⟶ U).op.toLoc).toFunctor.obj ξ)
    ((F.map (prod.snd : U ⨯ T ⟶ T).op.toLoc).toFunctor.obj η)
  exact ⟨pointFiberScheme I, ⟨pointFiberSchemeIso F ξ η e⟩⟩

lemma HasAtlas.mono {P Q : MorphismProperty Scheme.{u}} (h : HasAtlas F P) (hp : P ≤ Q) :
    HasAtlas F Q := by
  obtain ⟨U, ξ, hξ⟩ := h
  refine ⟨U, ξ, fun T η => ?_⟩
  obtain ⟨X, e, ha⟩ := hξ T η
  exact ⟨X, e, ha.mono (fun _ _ f hf => ⟨hp f hf.1, hf.2⟩)⟩

lemma IsDeligneMumford.isArtinStack (h : IsDeligneMumford F) : IsArtinStack F := by
  refine ⟨h.toIsGroupoidStack, h.diagonal, h.atlas.mono ?_⟩
  intro X Y f hf
  infer_instance

lemma IsSmoothSurjectivePresentation.isPresentation {U : Over S}
    {ξ : F.obj (.mk (op U))} (h : IsSmoothSurjectivePresentation F ξ) :
    IsPresentation F (@Smooth.{u}) ξ := by
  intro T η
  obtain ⟨V, e, hv, hs⟩ := h T η
  exact ⟨(AlgebraicSpace.schemeToSpace T.left).obj V, e,
    AlgebraicSpace.HasAtlasProperty.of_scheme V ⟨hv, hs⟩⟩

/-- A groupoid stack with scheme diagonal and a smooth scheme atlas is Artin. -/
lemma IsGroupoidStack.isArtinStack (h : IsGroupoidStack F)
    (hd : HasSchemeDiagonal F) (ha : HasSmoothSchemeAtlas F) : IsArtinStack F := by
  obtain ⟨U, ξ, hξ⟩ := ha
  exact ⟨h, hd.hasSpaceDiagonal, U, ξ, hξ.isPresentation⟩

end Langlands.AlgebraicGeometry.Stacks
