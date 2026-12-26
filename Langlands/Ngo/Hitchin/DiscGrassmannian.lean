import Langlands.Ngo.Hitchin.DiscTransition
import Langlands.Ngo.Hitchin.DiscLoopAction
import Langlands.GroupScheme.Loop.RigidityProof

/-! # Centralizer modifications as discrete local Picard points -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscLoop
open DiscFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

/-- Recognize a discrete category by its classes and the uniqueness of arrows. -/
def discreteClasses {C : Type u} [Category.{v} C] {Y : Type w} (f : C → Y)
    (hs : Function.Surjective f) (he : ∀ x y, f x = f y ↔ Nonempty (x ⟶ y))
    (hu : ∀ x y : C, Subsingleton (x ⟶ y)) : C ≌ Discrete Y := by
  let F : C ⥤ Discrete Y := {
    obj := fun x => Discrete.mk (f x)
    map := fun {x y} g => eqToHom (congrArg Discrete.mk ((he x y).mpr ⟨g⟩)) }
  have : F.Full := ⟨by
    intro x y g
    obtain ⟨h⟩ := (he x y).mp (Discrete.eq_of_hom g)
    exact ⟨h, Subsingleton.elim _ _⟩⟩
  have : F.Faithful := ⟨fun {x y} {_ _} _ => (hu x y).elim _ _⟩
  have : F.EssSurj := ⟨by
    rintro ⟨y⟩
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, ⟨Iso.refl _⟩⟩⟩
  have : F.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  exact F.asEquivalence

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {G' : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  {H : GroupScheme (discSpec A).left} (d : H ≅ discGroup G' A)

/-- Equality of classes detects arrows before changing the structure group. -/
theorem framed_eq_iff {P Q : FppfTorsor H} (p : Over.mk (puncture A).left ⟶ P.X)
    (q : Over.mk (puncture A).left ⟶ Q.X) :
    (Quotient.mk _ (framed d P p) : Grassmannian G' A) = Quotient.mk _ (framed d Q q) ↔
      ∃ v : P ⟶ Q, p ≫ v.iso.hom = q := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ : (framed d P p).Rel (framed d Q q) := Quotient.exact h
    obtain ⟨w, hw⟩ := (changeGroupFunctor d).map_surjective (X := P) (Y := Q) v
    exact ⟨w, (congrArg (fun g => p ≫ g.iso.hom) hw).trans hv⟩
  · rintro ⟨v, hv⟩
    exact framed_eq d v hv

/-- Returning a framed torsor to the original coordinates and back preserves its class. -/
theorem framed_cancel (x : Framed G' A) :
    (Quotient.mk _ (framed d (x.P.changeGroup d.symm) x.frame) : Grassmannian G' A) =
      Quotient.mk _ x :=
  Quotient.sound (show (framed d (x.P.changeGroup d.symm) x.frame).Rel x from
    ⟨x.P.changeGroupCancel d.symm, Category.comp_id _⟩)

include d in
theorem framed_unique [IsAffineHom G'.X.hom] {P Q : FppfTorsor H}
    (p : Over.mk (puncture A).left ⟶ P.X) (q : Over.mk (puncture A).left ⟶ Q.X)
    (v w : P ⟶ Q) (hv : p ≫ v.iso.hom = q) (hw : p ≫ w.iso.hom = q) : v = w :=
  (changeGroupFunctor d).map_injective
    (rigidity (framed d P p) (framed d Q q) (v.changeGroup d) (w.changeGroup d) hv hw)

section
variable {S : Scheme.{u}} {G : GroupScheme S} [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  {u : (discSpec A).left ⟶ S} {U : Over S} (i : Over.mk ((puncture A).left ≫ u) ⟶ U)
  (e : (baseChange u).obj G ≅ discGroup G' A) {I : Fiber G U} (s : Over.mk i.left ⟶ I.X)

local notation "j₀" => inclusion A u
local notation "r₀" => reindex G i
local notation "Mods" => StructuredArrow (Functor.obj r₀ I) (reindex G j₀)

/-- Read a relative torsor modification as a point of the affine Grassmannian. -/
def torsorClass (L : Mods) : Grassmannian G' A :=
  Quotient.mk _ (framed e L.right (torsorPoint i j₀ L s))

theorem torsorClass_surjective : Function.Surjective (torsorClass i e (I := I) s) := by
  intro y
  induction y using Quotient.inductionOn with | _ x =>
  let P : Fiber G (Over.mk u) := x.P.changeGroup e.symm
  obtain ⟨f, hf⟩ := (transitionEquiv i j₀ (I := I) P s).surjective x.frame
  rw [transitionEquiv_apply] at hf
  refine ⟨StructuredArrow.mk (Y := P) f, ?_⟩
  change (Quotient.mk _ (framed e P (through i j₀ f s)) : Grassmannian G' A) = _
  rw [hf]
  exact framed_cancel e x

theorem torsorClass_eq_iff (L M : Mods) :
    torsorClass i e (I := I) s L = torsorClass i e (I := I) s M ↔ Nonempty (L ⟶ M) := by
  unfold torsorClass
  rw [framed_eq_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨StructuredArrow.homMk v ?_⟩
    apply (transitionEquiv i j₀ (I := I) M.right s).injective
    rw [transitionEquiv_apply, transitionEquiv_apply, through_map]
    exact hv
  · rintro ⟨v⟩
    exact ⟨v.right, torsorPoint_map i j₀ v s⟩

/-- The whole modification groupoid is equivalent to the discrete category of
Grassmannian points, with object map `torsorClass`. -/
def torsorEquivalence [IsAffineHom G'.X.hom] : Mods ≌ Discrete (Grassmannian G' A) :=
  discreteClasses (torsorClass i e (I := I) s) (torsorClass_surjective i e s)
    (torsorClass_eq_iff i e s) fun _ _ => ⟨fun v w => StructuredArrow.hom_ext _ _
      (framed_unique e _ _ v.right w.right (torsorPoint_map i j₀ v s) (torsorPoint_map i j₀ w s))⟩

end

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {K' : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp) (P : HiggsFiber X a χ h)
  {u : (discSpec A).left ⟶ (family X S).left} {U : Over (family X S).left}
  (i : Over.mk ((puncture A).left ≫ u) ⟶ U) (θ : G' ⟶ K')

namespace Coordinates
variable {E P i θ} (c : Coordinates E P i θ) {I : Picard X J a}
  (v : 𝟙_ (Over U.left) ⟶ (I.pullback U.hom).X)
  [Flat (centralizer X J a).X.hom] [LocallyOfFinitePresentation (centralizer X J a).X.hom]
  [IsAffineHom G'.X.hom]

/-- The local Picard comparison on the disc groupoid in centralizer coordinates. -/
def picardEquivalence : HiggsFiber.DiscTorsor I i (inclusion A u) ≌
    Discrete (Grassmannian G' A) :=
  torsorEquivalence i c.e (I := I.pullback U.hom) (toUnit _ ≫ v)

theorem picardEquivalence_obj (L : HiggsFiber.DiscTorsor I i (inclusion A u)) :
    ((c.picardEquivalence (I := I) v).functor.obj L).as = Quotient.mk _ (c.picard v L) := rfl

end Coordinates

end Langlands.Ngo.Hitchin.DiscLoop
