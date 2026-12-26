import Langlands.Ngo.Hitchin.FramedReindex
import Langlands.GroupScheme.TorsorInverse
import Langlands.GroupScheme.TorsorTwistProof

/-! # Contracted product on classes of framed torsors -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin.FramedTorsor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {S : Scheme.{u}} {H : GroupScheme S} {Z : Over S}
  (P Q R : FramedTorsor H Z)

/-- Isomorphism classes with the frame retained. -/
def Classes (H : GroupScheme S) (Z : Over S) :=
  Quotient (isIsomorphicSetoid (FramedTorsor H Z))

/-- The class of a framed torsor. -/
def cls : Classes H Z := Quotient.mk _ P

theorem cls_surjective : Function.Surjective (cls (H := H) (Z := Z)) :=
  fun a => Quotient.exists_rep a

theorem cls_eq_iff : P.cls = Q.cls ↔ Nonempty (P ⟶ Q) :=
  Quotient.eq.trans Groupoid.isIsomorphic_iff_nonempty_hom

theorem cls_eq {P Q : FramedTorsor H Z} (f : P ⟶ Q) : P.cls = Q.cls :=
  (cls_eq_iff P Q).mpr ⟨f⟩

variable [IsCommMonObj H.X]

/-- The torsor associator takes the iterated frame to the iterated frame. -/
def productAssoc (D : ContractedProduct P.torsor Q.torsor) (W : ContractedProduct D.Q R.torsor)
    (E : ContractedProduct Q.torsor R.torsor) (V : ContractedProduct P.torsor E.Q) :
    (P.product Q D).product R W ⟶ P.product (Q.product R E) V where
  torsorMap := D.associator W E V
  comm := by
    change (lift (lift P.frame Q.frame ≫ D.q) R.frame ≫ W.q) ≫ _ =
      lift P.frame (lift Q.frame R.frame ≫ E.q) ≫ V.q
    rw [Category.assoc, D.lift_associator]

section Multiplication
variable [IsAffineHom H.X.hom]

/-- One choice of contracted product for each pair. -/
def contraction : ContractedProduct P.torsor Q.torsor :=
  (ContractedProduct.nonempty twistedTorsorStatement P.torsor Q.torsor).some

instance : Mul (Classes H Z) where
  mul := Quotient.map₂ (fun A B : FramedTorsor H Z => A.product B (A.contraction B)) (by
    intro A A' ⟨i⟩ B B' ⟨j⟩
    exact Groupoid.isIsomorphic_iff_nonempty_hom.mpr
      ⟨A.productMap B _ _ i.hom j.hom⟩)

/-- Every contracted product represents multiplication on classes. -/
theorem cls_product (D : ContractedProduct P.torsor Q.torsor) :
    (P.product Q D).cls = P.cls * Q.cls :=
  cls_eq (P.productMap Q D (P.contraction Q) (𝟙 _) (𝟙 _))

instance : CommSemigroup (Classes H Z) where
  mul_assoc a b c := by
    obtain ⟨A, rfl⟩ := cls_surjective a
    obtain ⟨B, rfl⟩ := cls_surjective b
    obtain ⟨C, rfl⟩ := cls_surjective c
    let D := A.contraction B
    let E := B.contraction C
    exact cls_eq (A.productAssoc B C D ((A.product B D).contraction C) E
      (A.contraction (B.product C E)))
  mul_comm a b := by
    obtain ⟨A, rfl⟩ := cls_surjective a
    obtain ⟨B, rfl⟩ := cls_surjective b
    exact cls_eq (A.productSymm B (A.contraction B) (B.contraction A))

end Multiplication

variable [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]

/-- The trivial torsor with its unit frame. -/
def unit (H : GroupScheme S) [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] (Z : Over S) :
    FramedTorsor H Z := ⟨FppfTorsor.trivial H, (1 : Z ⟶ H.X)⟩

instance : One (Classes H Z) := ⟨(unit H Z).cls⟩

/-- The torsor unit comparison preserves the frame. -/
def unitMap (D : ContractedProduct (unit H Z).torsor P.torsor) :
    P ⟶ (unit H Z).product P D where
  torsorMap := D.unitHom (1 : 𝟙_ (Over S) ⟶ H.X)
  comm := by
    rw [D.comp_unitHom]
    change lift (toUnit Z ≫ (1 : 𝟙_ (Over S) ⟶ H.X)) P.frame ≫ D.q =
      lift (1 : Z ⟶ H.X) P.frame ≫ D.q
    rw [MonObj.comp_one]

/-- Inverting the action preserves the underlying point. -/
def opposite : FramedTorsor H Z := ⟨P.torsor.inverse, P.frame⟩

/-- The difference of a frame from itself is the unit frame. -/
def evaluationMap (D : ContractedProduct P.opposite.torsor P.torsor) :
    P.opposite.product P D ⟶ unit H Z where
  torsorMap := P.torsor.evaluation D
  comm := by
    change (lift P.frame P.frame ≫ D.q) ≫ _ = (1 : Z ⟶ H.X)
    rw [Category.assoc, P.torsor.lift_evaluation]
    exact P.torsor.difference_eq (one_smul _ _)

variable [IsAffineHom H.X.hom]

private theorem one_mul_cls (a : Classes H Z) : 1 * a = a := by
  obtain ⟨A, rfl⟩ := cls_surjective a
  exact (cls_eq (A.unitMap ((unit H Z).contraction A))).symm

private theorem exists_inv_cls (a : Classes H Z) : ∃ b, b * a = 1 := by
  obtain ⟨A, rfl⟩ := cls_surjective a
  exact ⟨A.opposite.cls, cls_eq (A.evaluationMap (A.opposite.contraction A))⟩

instance : Inv (Classes H Z) := ⟨fun a => (exists_inv_cls a).choose⟩

/-- The commutative group of framed torsor classes. -/
instance classesGroup : CommGroup (Classes H Z) where
  one_mul := one_mul_cls
  mul_one a := (mul_comm a 1).trans (one_mul_cls a)
  inv_mul_cancel a := (exists_inv_cls a).choose_spec

@[simp] theorem cls_opposite : P.opposite.cls = P.cls⁻¹ :=
  eq_inv_of_mul_eq_one_left (cls_eq (P.evaluationMap (P.opposite.contraction P)))

end Langlands.Ngo.Hitchin.FramedTorsor
