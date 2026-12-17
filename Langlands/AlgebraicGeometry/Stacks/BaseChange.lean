import Langlands.AlgebraicGeometry.Stacks.AlgebraicStack
import Langlands.CategoryTheory.Sites.PseudofunctorPointFiberReindex
import Langlands.CategoryTheory.Sites.StackTransport
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Sites.Over

/-! # Scheme base change of stacks, diagonals and presentations -/

universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.CategoryTheory Langlands.CategoryTheory.StackPullback

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Stacks

variable {S S' : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}) (s : S' ⟶ S)

/-- Restrict a stack over `S` to schemes over `S'`. -/
abbrev baseChange : LocallyDiscrete (Over S')ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1} :=
  reindex (Over.map s) F

/-- Lift a point over `U` to a point over `U ×[S] S'`. -/
abbrev baseChangePoint {U : Over S} (ξ : F.obj (.mk (op U))) :
    (baseChange F s).obj (.mk (op ((Over.pullback s).obj U))) :=
  PseudofunctorPointFiberReindex.counitObj F (Over.mapPullbackAdj s) ξ

/-- Both ways of taking a scheme over `T.left` to a scheme over the image of `T`. -/
def iteratedSlicePostMapIso (T : Over S') :
    T.iteratedSliceBackward ⋙ Over.post (Over.map s) ≅
      ((Over.map s).obj T).iteratedSliceBackward :=
  NatIso.ofComponents
    (fun Z ↦ Over.isoMk (Over.isoMk (Iso.refl _) (by simp)) (by ext; simp))
    (by intro Z Z' q; ext; simp)

variable {T : Over S'}

/-- The point fibre of a lifted chart is the original fibre at the same test point. -/
def baseChangePointFiberIso {U : Over S} (ξ : F.obj (.mk (op U)))
    (η : (baseChange F s).obj (.mk (op T))) :
    pointFiberPresheaf (baseChange F s) (baseChangePoint F s ξ) η ≅
      pointFiberPresheaf F ξ (T := (Over.map s).obj T) η :=
  Functor.isoWhiskerLeft T.iteratedSliceBackward.op
      (PseudofunctorPointFiberReindex.adjPresheafIso F (Over.mapPullbackAdj s) ξ (T := T) η) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (NatIso.op (iteratedSlicePostMapIso s T)).symm _

variable (x y : (baseChange F s).obj (.mk (op T)))

/-- The morphism presheaf of the restriction on the slice of `T`. -/
def baseChangeHomIso :
    (baseChange F s).presheafHom x y ≅
      (Over.post (Over.map s)).op ⋙ F.presheafHom (S := (Over.map s).obj T) x y :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B q
    apply ConcreteCategory.hom_ext
    intro φ
    exact pullHom_reindex (Over.map s) F (M₁ := x) (M₂ := y)
      (f₁ := A.unop.hom) (f₂ := A.unop.hom) φ q.unop.left B.unop.hom B.unop.hom
        (Over.w q.unop) (Over.w q.unop))

/-- The diagonal fibre is computed on the same underlying scheme. -/
def baseChangeDiagonalIso :
    diagonalFiber (baseChange F s) x y ≅ diagonalFiber F (T := (Over.map s).obj T) x y :=
  Functor.isoWhiskerLeft T.iteratedSliceBackward.op (baseChangeHomIso F s x y) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (NatIso.op (iteratedSlicePostMapIso s T)).symm _

variable {F} {P : MorphismProperty Scheme.{u}}

lemma IsGroupoidStack.baseChange (h : IsGroupoidStack F) : IsGroupoidStack (baseChange F s) where
  groupoids T := h.groupoids ((Over.map s).obj T)
  descent := by
    let := h.descent
    have : PreservesLimitsOfShape WalkingCospan (Over.map s ⋙ Over.forget S) :=
      inferInstanceAs (PreservesLimitsOfShape WalkingCospan (Over.forget S'))
    have : PreservesLimitsOfShape WalkingCospan (Over.map s) :=
      preservesLimitsOfShape_of_reflects_of_preserves (Over.map s) (Over.forget S)
    exact isStack_reindex (Over.map s) F _ _ (Scheme.fppfTopology.over_map_coverPreserving s)

lemma HasSchemeDiagonal.baseChange (h : HasSchemeDiagonal F) :
    HasSchemeDiagonal (baseChange F s) := by
  intro T x y
  obtain ⟨X, ⟨e⟩⟩ := h ((Over.map s).obj T) x y
  exact ⟨X, ⟨e ≪≫ (baseChangeDiagonalIso F s x y).symm⟩⟩

lemma HasSpaceDiagonal.baseChange (h : HasSpaceDiagonal F) :
    HasSpaceDiagonal (baseChange F s) := by
  intro T x y
  obtain ⟨X, ⟨e⟩⟩ := h ((Over.map s).obj T) x y
  exact ⟨X, ⟨e ≪≫ (baseChangeDiagonalIso F s x y).symm⟩⟩

lemma IsPresentation.baseChange {U : Over S} {ξ : F.obj (.mk (op U))}
    (h : IsPresentation F P ξ) :
    IsPresentation (baseChange F s) P (baseChangePoint F s ξ) := by
  intro T η
  obtain ⟨X, ⟨e⟩, hX⟩ := h ((Over.map s).obj T) η
  exact ⟨X, ⟨e ≪≫ (baseChangePointFiberIso F s ξ η).symm⟩, hX⟩

lemma HasAtlas.baseChange (h : HasAtlas F P) : HasAtlas (baseChange F s) P := by
  obtain ⟨U, ξ, hξ⟩ := h
  exact ⟨_, _, hξ.baseChange s⟩

lemma IsArtinStack.baseChange (h : IsArtinStack F) : IsArtinStack (baseChange F s) :=
  ⟨h.toIsGroupoidStack.baseChange s, h.diagonal.baseChange s, h.atlas.baseChange s⟩

lemma IsDeligneMumford.baseChange (h : IsDeligneMumford F) : IsDeligneMumford (baseChange F s) :=
  ⟨h.toIsGroupoidStack.baseChange s, h.diagonal.baseChange s, h.atlas.baseChange s⟩

end Langlands.AlgebraicGeometry.Stacks
