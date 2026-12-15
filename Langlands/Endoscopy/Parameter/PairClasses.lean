import Langlands.Endoscopy.Parameter.TemperedProduct

/-! # Pairwise gamma products on lists of Arthur classes -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m n t : ℕ}

def associatedArtinClass : AClass nonarchimedean (weilSubgroup F E) m →
    LClass nonarchimedean (weilSubgroup F E) m :=
  associatedClass (artinNorm F E) fun A => (associatedArtinRep A).property

theorem associatedArtinClass_apply (A : ARep nonarchimedean (weilSubgroup F E) m) :
    associatedArtinClass (aClassOf A) = lClassOf (associatedArtinRep A) := rfl

namespace QuadraticWeilLift
variable (s : QuadraticWeilLift F E)

def conjugateAClass : AClass nonarchimedean (weilSubgroup F E) m →
    AClass nonarchimedean (weilSubgroup F E) m :=
  Quotient.map s.conjugateA (by
    rintro _ _ ⟨g,hg⟩
    exact ⟨g, fun x => hg (s.aData.c x)⟩)

private theorem inner_mul (A : ARep nonarchimedean (weilSubgroup F E) m)
    (b w : weilSubgroup F E) (d a : SL₂) :
    A.val ((b,1),1) * A.val ((b⁻¹ * w * b,d),a) = A.val ((w,d),a) * A.val ((b,1),1) := by
  rw [← map_mul, ← map_mul]
  simp [Prod.mk_mul_mk, ← mul_assoc]

theorem conjugateAClass_involutive : Function.Involutive (s.conjugateAClass (m := m)) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ A =>
    apply Quotient.sound
    refine ⟨A.val ((s.square,1),1), ?_⟩
    rintro ⟨⟨w,d⟩,a⟩
    change A.val ((s.square,1),1) * A.val ((s.action (s.action w),d),a) =
      A.val ((w,d),a) * A.val ((s.square,1),1)
    rw [s.action_action, inner_mul]

theorem conjugateAClass_lift (r : QuadraticWeilLift F E) :
    r.conjugateAClass (m := m) = s.conjugateAClass := by
  obtain ⟨b,rfl⟩ := s.exists_translate r
  funext x
  induction x using Quotient.inductionOn with
  | _ A =>
    apply Quotient.sound
    refine ⟨A.val ((b,1),1), ?_⟩
    rintro ⟨⟨w,d⟩,a⟩
    change A.val ((b,1),1) * A.val (((s.translate b).action w,d),a) =
      A.val ((s.action w,d),a) * A.val ((b,1),1)
    rw [s.translate_action, inner_mul]

variable (C : AClass nonarchimedean (weilSubgroup F E) m)
  (D : AClass nonarchimedean (weilSubgroup F E) n)
  (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)

def associatedTensorClass : LClass nonarchimedean (weilSubgroup F E) (m*n) :=
  associatedArtinClass (tensorAClass C (s.conjugateAClass D))

def classRatio (z : ℂ) : ℂ :=
  classGamma.{u,v} F E ψ μ (s.associatedTensorClass (diagonalAClass C) (diagonalAClass D)) z /
    classGamma.{u,v} F E ψ μ (s.associatedTensorClass (swapClass C) (swapClass D)) z

def classExponent : ℤ :=
  classOrder.{u,v} F E (s.associatedTensorClass (diagonalAClass C) (diagonalAClass D)) -
    classOrder.{u,v} F E (s.associatedTensorClass (swapClass C) (swapClass D))

variable {d : Fin t → ℕ} (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i))
  (Y : ∀ i, AClass nonarchimedean (weilSubgroup F E) (d i))

def classProduct (z : ℂ) : ℂ := ∏ i, ∏ j ∈ Finset.Ioi i, s.classRatio.{u,v} (Y i) (Y j) ψ μ z

def classSum : ℤ := ∑ i, ∑ j ∈ Finset.Ioi i, s.classExponent.{u,v} (Y i) (Y j)

theorem classProduct_apply : s.classProduct.{u,v} ψ μ (fun i => aClassOf (X i)) =
    s.pairProduct.{u,v} X ψ μ := rfl

theorem classSum_apply : s.classSum.{u,v} (fun i => aClassOf (X i)) = s.pairSum.{u,v} X := rfl

theorem classProduct_independent (r : QuadraticWeilLift F E)
    (ψ' : AdditiveCharacter F E) (μ' : HaarMeasure F E) (e : Equiv.Perm (Fin t)) :
    r.classProduct.{u,v} ψ' μ' (d := d ∘ e) (fun i => Y (e i)) = s.classProduct.{u,v} ψ μ Y := by
  have h : Y = fun i => aClassOf (Y i).out := funext fun i => (Quotient.out_eq (Y i)).symm
  rw [h]
  exact s.pairProduct_independent (fun i => (Y i).out) ψ μ r ψ' μ' e

theorem classSum_independent (r : QuadraticWeilLift F E) (e : Equiv.Perm (Fin t)) :
    r.classSum.{u,v} (d := d ∘ e) (fun i => Y (e i)) = s.classSum.{u,v} Y := by
  have h : Y = fun i => aClassOf (Y i).out := funext fun i => (Quotient.out_eq (Y i)).symm
  rw [h]
  exact (r.pairSum_perm (fun i => (Y i).out) e).trans (s.pairSum_lift _ r)

theorem classProduct_tempered (h : ∀ i, TemperedAClass (Y i)) :
    ExtendsAtZero (s.classProduct.{u,v} ψ μ Y) 1 ∧ s.classSum.{u,v} Y = 0 := by
  unfold TemperedAClass at h
  choose X hX ht using h
  rw [← funext hX]
  exact ⟨s.pairProduct_extends_tempered ψ μ X ht, s.pairSum_tempered X ht⟩

theorem classProduct_order (hM : ParityMatrixStatement.{u}) {a : ℂ}
    (h : ∀ i, ∃ A, aClassOf A = Y i ∧ HasParity s.aData A.val a) :
    ExtendsAtZero (s.classProduct.{u,v} ψ μ Y) ((-1 : ℂ) ^ s.classSum.{u,v} Y) := by
  choose X hX hp using h
  rw [← funext hX]
  exact s.pairProduct_order ψ μ hM X hp

end QuadraticWeilLift
end Langlands.Endoscopy.Parameter
