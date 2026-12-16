import Langlands.Ngo.Hitchin.Base
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Cameral covers and the two regular semisimple opens

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.5, 4.10 and 5.3.1.
Use `π : T ⟶ C` for the twisted toral map and `rs` for the regular semisimple open.
-/

noncomputable section

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {S S' : Over B} {T C : Over X.left}

/-- The projection of a family to its parameter scheme. -/
abbrev projection (S : Over B) : (family X S).left ⟶ S.left := pullback.fst S.hom X.hom

/-- A change of test scheme gives a cartesian square of families. -/
theorem family_isPullback (f : S' ⟶ S) :
    IsPullback ((Over.pullback X.hom).map f).left (projection X S') (projection X S) f.left := by
  refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback S.hom X.hom).flip
  · rw [Over.w f]
    change IsPullback (((Over.pullback X.hom).map f).left ≫ pullback.snd S.hom X.hom)
      (pullback.fst S'.hom X.hom) X.hom S'.hom
    rw [show ((Over.pullback X.hom).map f).left ≫ pullback.snd S.hom X.hom =
      pullback.snd S'.hom X.hom from Over.w ((Over.pullback X.hom).map f)]
    exact (IsPullback.of_hasPullback S'.hom X.hom).flip
  · simp [projection]

/-- Pull back the twisted toral map along the characteristic parameter. -/
def cameralCover (π : T ⟶ C) (a : Parameter X C S) : Over (family X S).left :=
  Over.mk (pullback.snd π.left a.left)

/-- The map from the cameral curve to the twisted toral scheme. -/
abbrev cameralLift (π : T ⟶ C) (a : Parameter X C S) :
    (cameralCover X π a).left ⟶ T.left := pullback.fst π.left a.left

theorem cameral_isPullback (π : T ⟶ C) (a : Parameter X C S) :
    IsPullback (cameralLift X π a) (cameralCover X π a).hom π.left a.left :=
  IsPullback.of_hasPullback _ _

instance cameral_finite (π : T ⟶ C) (a : Parameter X C S) [IsFinite π.left] :
    IsFinite (cameralCover X π a).hom :=
  inferInstanceAs (IsFinite (pullback.snd π.left a.left))

instance cameral_flat (π : T ⟶ C) (a : Parameter X C S) [Flat π.left] :
    Flat (cameralCover X π a).hom :=
  inferInstanceAs (Flat (pullback.snd π.left a.left))

variable (rs : C.left.Opens) (a : Parameter X C S)

/-- The part of the curve family on which the characteristic is regular semisimple. -/
def regularOpen : (family X S).left.Opens := a.left ⁻¹ᵁ rs

/-- The open of parameters with nonempty regular semisimple locus in the fibre. -/
def genericallyRegular [Smooth X.hom] : S.left.Opens :=
  ⟨projection X S '' (regularOpen X rs a : Set (family X S).left),
    (projection X S).isOpenMap _ (regularOpen X rs a).isOpen⟩

theorem mem_genericallyRegular [Smooth X.hom] (s : S.left) :
    s ∈ genericallyRegular X rs a ↔
      ∃ y : (family X S).left, a.left y ∈ rs ∧ projection X S y = s := Iff.rfl

/-- The generic open commutes with every change of test scheme. -/
theorem genericallyRegular_pullback [Smooth X.hom] (f : S' ⟶ S) :
    genericallyRegular X rs ((Over.pullback X.hom).map f ≫ a) =
      f.left ⁻¹ᵁ genericallyRegular X rs a := by
  apply TopologicalSpace.Opens.ext
  exact Scheme.image_preimage_eq_of_isPullback (family_isPullback X f) (regularOpen X rs a)

/-- A marked point of the curve varying over the test scheme. -/
def mark (x : S ⟶ X) : S.left ⟶ (family X S).left :=
  pullback.lift (𝟙 S.left) x.left (by simp)

@[reassoc (attr := simp)]
theorem mark_projection (x : S ⟶ X) : mark X x ≫ projection X S = 𝟙 _ :=
  pullback.lift_fst _ _ _

/-- The open of parameters regular semisimple at the marked point. -/
def regularAt (x : S ⟶ X) : S.left.Opens := mark X x ⁻¹ᵁ regularOpen X rs a

theorem regularAt_le_genericallyRegular [Smooth X.hom] (x : S ⟶ X) :
    regularAt X rs a x ≤ genericallyRegular X rs a := by
  intro s hs
  refine ⟨mark X x s, hs, ?_⟩
  rw [← Scheme.Hom.comp_apply, mark_projection]
  rfl

/-- Restriction of the marked section to the open of regular semisimple values. -/
def regularMark (x : S ⟶ X) : (regularAt X rs a x).toScheme ⟶ (family X S).left :=
  (regularAt X rs a x).ι ≫ mark X x

/-- Lifts of the marked point to the cameral curve over the marked regular open. -/
def pointedBase (π : T ⟶ C) (x : S ⟶ X) : Over (regularAt X rs a x).toScheme :=
  Over.mk (pullback.snd (cameralCover X π a).hom (regularMark X rs a x))

/-- The universal lift over the pointed cover. -/
abbrev pointedLift (π : T ⟶ C) (x : S ⟶ X) :
    (pointedBase X rs a π x).left ⟶ (cameralCover X π a).left :=
  pullback.fst (cameralCover X π a).hom (regularMark X rs a x)

theorem pointed_isPullback (π : T ⟶ C) (x : S ⟶ X) :
    IsPullback (pointedLift X rs a π x) (pointedBase X rs a π x).hom
      (cameralCover X π a).hom (regularMark X rs a x) :=
  IsPullback.of_hasPullback _ _

/-- Equivalently, the marked lift is obtained by pulling back the toral map at evaluation. -/
theorem pointed_toral_isPullback (π : T ⟶ C) (x : S ⟶ X) :
    IsPullback (pointedLift X rs a π x ≫ cameralLift X π a) (pointedBase X rs a π x).hom
      π.left (regularMark X rs a x ≫ a.left) :=
  (pointed_isPullback X rs a π x).paste_horiz (cameral_isPullback X π a)

end Langlands.Ngo.Hitchin
