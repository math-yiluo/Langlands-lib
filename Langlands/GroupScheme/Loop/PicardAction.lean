import Langlands.GroupScheme.Loop.IntegralAction
import Langlands.GroupScheme.Loop.Picard
import Langlands.GroupScheme.TorsorTwistAssociator

/-! # The Picard action on a locus preserved by twists -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))} {θ : J ⟶ G}

namespace Framed.IntegralAction

variable {x : Framed G A} (a : IntegralAction θ x) [IsCommMonObj J.X]

/-- The residual action is again integral for the same homomorphism. -/
def residual (p : Framed J A) (D : a.Twist p) : IntegralAction θ (a.twist p D) := by
  letI := a.action
  refine ⟨D.residualAction, D.residual_commute a.commute, ?_⟩
  intro W h t
  let := D.residualAction
  change h • (t ≫ lift p.frame x.frame ≫ D.q) =
    _ • (t ≫ lift p.frame x.frame ≫ D.q)
  rw [comp_lift_assoc, D.residual_smul]
  exact (congrArg (fun r => lift (t ≫ p.frame) r ≫ D.q) (a.frame h t)).trans
    (D.equivariant _ _ _)

theorem twist_assoc (p q : Framed J A) (C : ContractedProduct p.P q.P)
    (W : a.Twist (p.product q C)) (U : a.Twist q) (V : (a.residual q U).Twist p) :
    (a.twist _ W).Rel ((a.residual q U).twist p V) := by
  let := a.action
  let := U.residualAction
  exact ⟨TwistedTorsor.associator C W U V, (Category.assoc _ _ _).trans
    (TwistedTorsor.lift_associator C W U V p.frame q.frame x.frame)⟩

variable [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

private theorem change_frame {S : Scheme.{u}} {H K : GroupScheme S}
    [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    {R : FppfTorsor K} [ModObj H.X R.X] (E : TwistedTorsor (trivial H) R)
    {W : Over S} (h : W ⟶ H.X) (r s : W ⟶ R.X) (he : h • s = r) :
    s ≫ (E.unitHom (1 : 𝟙_ _ ⟶ H.X)).iso.hom = lift h r ≫ E.q := by
  rw [E.comp_unitHom, MonObj.comp_one]
  have e := E.invariant h (1 : W ⟶ H.X) s
  rw [he] at e
  exact e.symm.trans (congrArg (fun j : W ⟶ H.X => lift j r ≫ E.q) (mul_one h))

omit [IsCommMonObj J.X] in
/-- With a trivial twisting torsor only the frame changes. -/
theorem twist_loop (j : (loop J).obj A) (D : a.Twist (ofLoop J j)) :
    (a.twist (ofLoop J j) D).Rel
      ⟨x.P, ((loopEquiv J A).symm j ≫ ((baseChange (discSpec A).hom).map θ).hom.hom)
        • x.frame⟩ := by
  let := a.action
  let E : TwistedTorsor (trivial (discGroup J A)) x.P := D
  let h := (loopEquiv J A).symm j
  let g : Over.mk (puncture A).left ⟶ (discGroup G A).X :=
    h ≫ ((baseChange (discSpec A).hom).map θ).hom.hom
  apply Rel.symm
  refine ⟨E.unitHom (1 : 𝟙_ _ ⟶ (discGroup J A).X), ?_⟩
  change (g • x.frame) ≫ _ = lift h x.frame ≫ E.q
  have fh : a.action.act h x.frame = g⁻¹ • x.frame := by
    have e := a.frame h (𝟙 _)
    rw [Category.id_comp] at e
    exact e
  have act : h • (g • x.frame) = x.frame := by
    exact (a.commute h g x.frame).trans (by rw [fh, smul_inv_smul])
  exact change_frame E h x.frame (g • x.frame) act

end Framed.IntegralAction

namespace Picard

/-- Every representative of a class in the locus carries an integral action
whose twists remain in the locus. -/
def Stable (θ : J ⟶ G) (X : Set (Grassmannian G A)) : Prop :=
  ∀ x : Framed G A, Quotient.mk _ x ∈ X →
    ∃ a : Framed.IntegralAction θ x, ∀ (p : Framed J A) (D : a.Twist p),
      Quotient.mk _ (a.twist p D) ∈ X

variable (ht : TwistedTorsorStatement.{u}) [IsAffineHom J.X.hom] [IsAffineHom G.X.hom]
  {X : Set (Grassmannian G A)} (hs : Stable θ X)

/-- Twist a class using representatives. -/
def act (p : Grassmannian J A) (z : X) : X := by
  have hz : Quotient.mk _ z.val.out ∈ X := by rw [Quotient.out_eq]; exact z.property
  let a := (hs z.val.out hz).choose
  let D := (a.exists_twist ht p.out).some
  exact ⟨Quotient.mk _ (a.twist p.out D), (hs z.val.out hz).choose_spec p.out D⟩

variable [Flat J.X.hom]

theorem act_val (p : Framed J A) (x : Framed G A) (z : X) (hz : z.val = Quotient.mk _ x)
    (a : Framed.IntegralAction θ x) (D : a.Twist p) :
    (act ht hs (Quotient.mk _ p) z).val = Quotient.mk _ (a.twist p D) := by
  have hp : (Quotient.mk _ p).out.Rel p := Quotient.exact (Quotient.out_eq (Quotient.mk _ p))
  have hx : z.val.out.Rel x := Quotient.exact ((Quotient.out_eq _).trans hz)
  apply Quotient.sound
  exact Framed.IntegralAction.twist_rel _ a hp hx _ D

variable [IsCommMonObj J.X] [LocallyOfFinitePresentation J.X.hom]

omit [IsCommMonObj J.X] in
theorem act_loop (j : (loop J).obj A) (x : Framed G A) (z : X)
    (hz : z.val = Quotient.mk _ x) :
    (act ht hs (Quotient.mk _ (ofLoop J j)) z).val =
      Quotient.mk _ (show Framed G A from
        ⟨x.P, ((loopEquiv J A).symm j ≫ ((baseChange (discSpec A).hom).map θ).hom.hom)
          • x.frame⟩) := by
  obtain ⟨a, -⟩ := hs x (hz ▸ z.property)
  obtain ⟨D⟩ := a.exists_twist ht (ofLoop J j)
  exact (act_val ht hs _ _ z hz a D).trans (Quotient.sound (a.twist_loop j D))

omit [IsCommMonObj J.X] in
theorem unit_act (z : X) : act ht hs (unit J A) z = z := by
  apply Subtype.ext
  rw [unit, act_loop ht hs _ z.val.out z (Quotient.out_eq _).symm, map_one,
    MonObj.one_comp, one_smul]
  exact Quotient.out_eq _

omit [LocallyOfFinitePresentation J.X.hom] in
theorem mul_act (p q : Grassmannian J A) (z : X) :
    act ht hs (mul ht p q) z = act ht hs p (act ht hs q z) := by
  induction p using Quotient.inductionOn with | _ p =>
  induction q using Quotient.inductionOn with | _ q =>
  obtain ⟨C⟩ := ContractedProduct.nonempty ht p.P q.P
  let x := z.val.out
  have hz : z.val = Quotient.mk _ x := (Quotient.out_eq _).symm
  obtain ⟨a, -⟩ := hs x (hz ▸ z.property)
  obtain ⟨W⟩ := a.exists_twist ht (p.product q C)
  obtain ⟨U⟩ := a.exists_twist ht q
  obtain ⟨V⟩ := (a.residual q U).exists_twist ht p
  apply Subtype.ext
  rw [mul_mk ht p q C, act_val ht hs _ x z hz a W,
    act_val ht hs p _ _ (act_val ht hs q x z hz a U) (a.residual q U) V]
  exact Quotient.sound (a.twist_assoc p q C W U V)

/-- Action of the commutative group of framed torsor classes. -/
@[instance_reducible]
def mulAction :
    letI := commGroup ht J A
    MulAction (Grassmannian J A) X :=
  letI := commGroup ht J A
  { smul := act ht hs
    one_smul := unit_act ht hs
    mul_smul := mul_act ht hs }

end Picard
end Langlands.GroupScheme.Loop
