import Langlands.Ngo.ToralQuotient
import Langlands.GroupScheme.Multiplicative
import Langlands.GroupScheme.SchemeAction

/-! # Dilation on the split toral quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u v w z

namespace Langlands.Ngo

section Points

variable {R : Type u} [CommRing R] {X : Type v} [AddCommGroup X]
    {A : Type w} [CommRing A] [Algebra R A]

/-- Dilation of a toral point by a scalar of its test algebra. -/
def dilateToralPoint (a : A) (x : toralAlgebra R X →ₐ[R] A) : toralAlgebra R X →ₐ[R] A :=
  SymmetricAlgebra.lift (a • (x.toLinearMap.comp (SymmetricAlgebra.ι R _)))

@[simp] theorem dilateToralPoint_linear (a : A) (x : toralAlgebra R X →ₐ[R] A) (χ : X) :
    dilateToralPoint a x (toralLinear R χ) = a * x (toralLinear R χ) := by
  simp [dilateToralPoint, toralLinear]

variable {I : Type z} {Y : Type*} [AddCommGroup Y] (P : RootDatum I X Y)

theorem dilateToralPoint_action (a : A) (x : toralAlgebra R X →ₐ[R] A) (w : P.weylGroup) :
    dilateToralPoint a (x.comp (toralAction R P w)) =
      (dilateToralPoint a x).comp (toralAction R P w) := by
  apply toralAlgHom_ext
  intro χ
  simp

/-- The weight on points with a specified lift comes from the full root product. -/
theorem dilateToralPoint_discriminant [Finite I] (a : A) (x : toralAlgebra R X →ₐ[R] A) :
    dilateToralPoint a x (rootDiscriminant R P).val =
      a ^ Nat.card I * x (rootDiscriminant R P).val := by
  let _ := Fintype.ofFinite I
  simp [rootDiscriminant_val, Finset.prod_mul_distrib, Nat.card_eq_fintype_card]

end Points

variable (R : Type u) [CommRing R] {X : Type u} [AddCommGroup X]
    {I : Type v} {Y : Type w} [AddCommGroup Y] (P : RootDatum I X Y)

/-- Algebra coordinates for the affine points of the quotient. -/
def toralBasePoints (A : Type u) [CommRing A] [Algebra R A] :
    (toralInvariants R P →ₐ[R] A) ≃
      ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)) ⟶ toralBase R P) where
  toFun f := (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op
  invFun c := (algSpec.fullyFaithful.preimage c).unop.hom
  left_inv := by intro f; simp
  right_inv := fun c => algSpec.fullyFaithful.map_preimage c

/-- Compatible actions of the multiplicative group, with scalar source action
and the discriminant formula on the entire quotient. -/
structure ToralDilation [Finite I] where
  spaceAction : SchemeAction (Gm (Spec (CommRingCat.of R))).toGrp (toralSpace R X)
  baseAction : SchemeAction (Gm (Spec (CommRingCat.of R))).toGrp (toralBase R P)
  linear : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Aˣ)
      (x : toralAlgebra R X →ₐ[R] A),
    spaceAction.act ((Gm.affinePointsEquiv (R := CommRingCat.of A)
      ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))).hom).symm a)
      ((algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom x).op) =
      (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (dilateToralPoint a.val x)).op
  equivariant : ∀ {T : Over (Spec (CommRingCat.of R))}
      (t : T ⟶ (Gm (Spec (CommRingCat.of R))).X) (x : T ⟶ toralSpace R X),
    spaceAction.act t x ≫ toralCover R P = baseAction.act t (x ≫ toralCover R P)
  weight : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Aˣ)
      (c : toralInvariants R P →ₐ[R] A),
    (toralBasePoints R P A).symm (baseAction.act ((Gm.affinePointsEquiv (R := CommRingCat.of A)
      ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))).hom).symm a)
      (toralBasePoints R P A c)) (rootDiscriminant R P) =
      a.val ^ Nat.card I * c (rootDiscriminant R P)

/-- Existence and uniqueness of the compatible scheme actions. -/
def ToralDilationStatement : Prop :=
  ∀ (R X : Type u) [CommRing R] [AddCommGroup X] (I : Type v) [Finite I]
    (Y : Type w) [AddCommGroup Y] (P : RootDatum I X Y),
    Nonempty (ToralDilation R P) ∧ Subsingleton (ToralDilation R P)

end Langlands.Ngo
