import Langlands.Ngo.Hitchin.Cameral
import Langlands.GroupScheme.InvariantPullback
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# The pointed étale cover and the Weyl action at a mark

Ngô §5.3.1. Evaluate the characteristic at a marked point and pull the
regular semisimple toral torsor back along this evaluation.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme

universe u

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {T C : Over X.left}
    (rs : C.left.Opens) (a : Parameter X C A) (π : T ⟶ C) (x : A ⟶ X)

/-- The mark as a family of points of the curve over the regular-at-the-mark open. -/
abbrev regularMarkedFamily : Over X.left :=
  Over.mk (regularMark X rs a x ≫ (family X A).hom)

/-- Evaluate the characteristic at the mark, on the regular-at-the-mark open. -/
def markedCharacteristic : regularMarkedFamily X rs a x ⟶ C :=
  Over.homMk (regularMark X rs a x ≫ a.left) (by
    rw [Category.assoc, Over.w]; rfl)

/-- The iterated pullback defining the pointed base is the pullback of
the toral morphism along evaluation at the mark. -/
def pointedToralIso : pointedBase X rs a π x ≅
    SchemeAction.InvariantPullback.cover π (markedCharacteristic X rs a x) :=
  Over.isoMk (pointed_toral_isPullback X rs a π x).isoPullback
    (pointed_toral_isPullback X rs a π x).isoPullback_hom_snd

/-- Forget the lift and regard a pointed parameter as a characteristic. -/
abbrev forgetLift : (pointedBase X rs a π x).left ⟶ A.left :=
  (pointedBase X rs a π x).hom ≫ (regularAt X rs a x).ι

/-- The map from the pointed space to the generically regular open. -/
def forgetToRegular [Smooth X.hom] :
    (pointedBase X rs a π x).left ⟶ (genericallyRegular X rs a).toScheme :=
  (pointedBase X rs a π x).hom ≫ A.left.homOfLE (regularAt_le_genericallyRegular X rs a x)

variable (W : GroupScheme X.left)

/-- The group at the mark, over the open on which the mark is regular. -/
abbrev markedWeyl : GroupScheme (regularAt X rs a x).toScheme :=
  (baseChange (regularMarkedFamily X rs a x).hom).obj W

variable {W} (ρ : SchemeAction W T)

/-- On the regular semisimple open the toral action is simply transitive
in a fibre, on points over every test scheme. -/
def SimplyTransitiveOver : Prop :=
  ∀ (R : Over X.left) (t t' : R ⟶ T), t ≫ π = t' ≫ π →
    Set.range (t.left ≫ π.left) ⊆ (rs : Set C.left) →
      ∃! w : R ⟶ W.X, ρ.act w t = t'

/-- Transport the pulled back action to the actual scheme of lifts. -/
@[instance_reducible]
def pointedAction (hπ : ρ.IsInvariant π) :
    SchemeAction (markedWeyl X rs a x W) (pointedBase X rs a π x) := by
  letI := ρ.invariantPullback π (markedCharacteristic X rs a x) hπ
  haveI : IsMonHom (Iso.refl (markedWeyl X rs a x W).X).hom :=
    inferInstanceAs (IsMonHom (𝟙 (markedWeyl X rs a x W).X))
  exact ModObj.ofIso (Iso.refl (markedWeyl X rs a x W).X) (pointedToralIso X rs a π x).symm

/-- The pointed parameter space is a finite étale Weyl torsor over the
regular-at-the-mark open and is étale over the generically regular open. -/
def PointedTorsorStatement : Prop :=
  ∀ {B : Scheme.{u}} (X : Over B) [Smooth X.hom] (A : Over B)
    (T C : Over X.left) (π : T ⟶ C) [IsFinite π.left] [Surjective π.left]
    (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
    (W : GroupScheme X.left) [IsFinite W.X.hom] [Etale W.X.hom]
    (ρ : SchemeAction W T) (hπ : ρ.IsInvariant π), SimplyTransitiveOver X rs π ρ →
    ∀ (a : Parameter X C A) (x : A ⟶ X),
      let P := pointedBase X rs a π x
      letI := pointedAction X rs a π x ρ hπ
      IsFinite P.hom ∧ Etale P.hom ∧ Surjective P.hom ∧
      IsIso (ModObj.leftSMul (markedWeyl X rs a x W).X P) ∧
      Etale (forgetToRegular X rs a π x) ∧
      forgetToRegular X rs a π x ≫ (genericallyRegular X rs a).ι = forgetLift X rs a π x ∧
      Etale (forgetLift X rs a π x) ∧
      Set.range (forgetLift X rs a π x) = (regularAt X rs a x : Set A.left)

end Langlands.Ngo.Hitchin
