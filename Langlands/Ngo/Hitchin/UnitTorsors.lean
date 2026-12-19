import Langlands.Ngo.Hitchin.UnitRestriction
import Langlands.Ngo.Hitchin.GmFrames

/-! # Restriction of multiplicative torsors and the contracted product -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

variable {X Y : Scheme.{u}} {p : X ⟶ Y} {J : CommGroupScheme Y}

/-- Restricting a multiplicative torsor from the cover represents its points
on every pulled back test. The comparison respects the specified unit action. -/
structure UnitTorsorEquivalence (E : UnitRestriction p J) where
  equiv : GmTorsor X ≌ FppfTorsor J.toGrp
  points : ∀ (P : GmTorsor X) (T : Over Y),
    (T ⟶ (equiv.functor.obj P).X) ≃ ((Over.pullback p).obj T ⟶ P.X)
  restrict : ∀ (P : GmTorsor X) {T T' : Over Y} (a : T' ⟶ T)
    (x : T ⟶ (equiv.functor.obj P).X),
    points P T' (a ≫ x) = (Over.pullback p).map a ≫ points P T x
  scalar : ∀ (P : GmTorsor X) {T : Over Y} (g : T ⟶ J.X)
    (x : T ⟶ (equiv.functor.obj P).X),
    points P T (g • x) = E.gmPoints T g • points P T x
  map : ∀ {P Q : GmTorsor X} (f : P ⟶ Q) {T : Over Y} (x : T ⟶ (equiv.functor.obj P).X),
    points Q T (x ≫ (equiv.functor.map f).iso.hom) = points P T x ≫ f.iso.hom

/-- Weil restriction along a finite locally free morphism identifies multiplicative
torsors with torsors for the corresponding group of units. -/
def UnitTorsorStatement : Prop :=
  ∀ {X Y : Scheme.{u}} (p : X ⟶ Y) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    (J : CommGroupScheme Y) [IsAffineHom J.X.hom] [Smooth J.X.hom]
    (E : UnitRestriction p J), Nonempty (UnitTorsorEquivalence E)

namespace UnitTorsorEquivalence

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {E : UnitRestriction p J} (F : UnitTorsorEquivalence E) {P Q : GmTorsor X}
  (D : ContractedProduct P Q)

/-- The quotient map on the restrictions is obtained by pairing the two
universal sections on the cover. -/
def productMap : (F.equiv.functor.obj P).X ⊗ (F.equiv.functor.obj Q).X ⟶
    (F.equiv.functor.obj D.Q).X :=
  (F.points D.Q _).symm (lift (F.points P _ (fst _ _)) (F.points Q _ (snd _ _)) ≫ D.q)

theorem points_productMap {T : Over Y} (x : T ⟶ (F.equiv.functor.obj P).X)
    (y : T ⟶ (F.equiv.functor.obj Q).X) :
    F.points D.Q T (lift x y ≫ F.productMap D) =
      lift (F.points P T x) (F.points Q T y) ≫ D.q := by
  rw [F.restrict, productMap, Equiv.apply_symm_apply, ← Category.assoc, comp_lift,
    ← F.restrict, ← F.restrict, lift_fst, lift_snd]

private def productEquiv {T : Over Y} (x : T ⟶ (F.equiv.functor.obj P).X) :
    (T ⟶ (F.equiv.functor.obj Q).X) ≃ (T ⟶ (F.equiv.functor.obj D.Q).X) :=
  letI := Q.inverseAction
  ((F.points Q T).trans (D.isTwist.pointEquiv (F.points P T x))).trans (F.points D.Q T).symm

private lemma productEquiv_apply {T : Over Y} (x : T ⟶ (F.equiv.functor.obj P).X)
    (y : T ⟶ (F.equiv.functor.obj Q).X) :
    F.productEquiv D x y = lift x y ≫ F.productMap D := by
  apply (F.points D.Q T).injective
  rw [points_productMap, productEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private theorem isIso_pair : IsIso (lift (fst _ _) (F.productMap D)) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro T
  rw [Function.bijective_iff_existsUnique]
  intro z
  change ∃! a : T ⟶ (F.equiv.functor.obj P).X ⊗ (F.equiv.functor.obj Q).X,
    a ≫ lift (fst _ _) (F.productMap D) = z
  refine ⟨lift (z ≫ fst _ _) ((F.productEquiv D (z ≫ fst _ _)).symm (z ≫ snd _ _)), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
    · rw [Category.assoc, lift_snd, ← productEquiv_apply, Equiv.apply_symm_apply]
  · intro a ha
    subst z
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, lift_fst]
    · rw [lift_snd, Category.assoc, lift_fst, Category.assoc, lift_snd]
      apply (F.productEquiv D (a ≫ fst _ _)).injective
      rw [Equiv.apply_symm_apply, productEquiv_apply, ← comp_lift, lift_fst_snd, Category.comp_id]

/-- The restriction of the product torsor is a contracted product of the restrictions. -/
def product : ContractedProduct (F.equiv.functor.obj P) (F.equiv.functor.obj Q) where
  Q := F.equiv.functor.obj D.Q
  q := F.productMap D
  smul_left := by
    intro T g x y
    apply (F.points D.Q T).injective
    rw [points_productMap, F.scalar, D.smul_left, F.scalar, points_productMap]
  smul_right := by
    intro T g x y
    apply (F.points D.Q T).injective
    rw [points_productMap, F.scalar, D.smul_right, F.scalar, points_productMap]
  isIso_pair := F.isIso_pair D

end UnitTorsorEquivalence
end Langlands.Ngo.Hitchin
