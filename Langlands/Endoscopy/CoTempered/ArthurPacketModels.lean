import Langlands.Endoscopy.CoTempered.ArthurPacketOperators
import Langlands.Endoscopy.CoTempered.ArthurTensor

/-! # The regular operator models of a packet stage -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o a d f l k n m

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false

/-- Regular Weyl operators in coordinates on each induction in a presentation. -/
structure Presentation.ArthurModels {E : Blocks.{u,v,w}} {S T : Level.{u,v,w,i,g,r,o,m} E}
    {t : ℕ} (P : Presentation.{u,v,w,i,g,r,o,k,n,m} S T t) where
  [loc : LocallyCompactSpace T.G]
  [nonarch : NonarchimedeanGroup T.G]
  act : ∀ c n, ArthurAction.{g,r,max g r} T.G (P.op c n)
  parabolic : ∀ c n, (act c n).D.P = (P.ind c).P
  coord : ∀ c n, (P.ind c).levi ≃ₗ[ℂ] (act c n).V
  value : ∀ c n x f, (act c n).value x f = coord c n (f.1.1 x)

namespace PacketCoordinates

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {x : Key K} {R : D.Operators} {p : B.Presentation x}

/-- Unpaired Arthur data at a single parabolic, indexed by the residual classes. -/
structure ArthurLines (R : D.Operators) (p : B.Presentation x) where
  [nonarch : NonarchimedeanGroup (B.group x).X]
  Z : ∀ c, R.GenericRealization p c
  J : ∀ c, ArthurOperatorData.{g,r,d,f,l,0} ((Z c).model.rep (R.linear.inducing p c))
    (Z c).lift (Z c).scalar (Z c).family

namespace ArthurLines

variable (F : ArthurLines.{u,v,w,i,g,r,o,a,d,f,l} R p) (T : Action R p)

private theorem op_eval (c : p.Class) (n : p.Normalizer) (s : R.Space p c) (y : (B.group x).X) :
    (T.act c n s).1.1 y = R.extension p n.2 n.1.toAdd c ((R.normalized p n.2 c s).1.1 y) := by
  obtain ⟨z, rfl⟩ := p.word_surjective n
  rw [← T.agree c z]
  rfl

/-- Read the actual action using the Weyl part of `n` and its residual component. -/
def action (c : p.Class) (n : p.Normalizer) : letI := F.nonarch
    ArthurAction.{g,r,max g r} (B.group x).X (T.act c n) := by
  letI := F.nonarch
  let Z := F.Z c
  let π := R.linear.inducing p c
  let h := Z.model.rep_levi π
  exact {
    D := Z.model.D
    closed := (F.J c).closed
    V := (T.ind c).levi
    π := Z.model.rep π
    smooth := (F.J c).smooth
    w := Z.lift n.2
    C := (F.J c).line n.2
    F := Z.family (Z.model.rep π)
    regular := (F.J c).regular n.2
    c := Z.scalar n.2
    read := {
      toLinearMap := (Z.model.toD h).toLinearMap
      invFun := Z.model.fromD h
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    extension := (R.extension p n.2 n.1.toAdd c).toLinearEquiv.toLinearMap
    op := fun s y => (op_eval T c n s y).trans
      (congrArg (R.extension p n.2 n.1.toAdd c) (Z.normalized_eq n.2 s y)) }

/-- Regular models for the stage of any splitting in these packet coordinates. -/
def models {A : PacketCoordinates B} {L : A.Row p.residual} {M : A.Row x}
    (J : LiftData L M T) (N : p.Counts) (H : BlockData A p) (S : R.Splitting p N) :
    (J.stage N H S).ArthurModels where
  nonarch := F.nonarch
  act := F.action T
  parabolic := by
    let := F.nonarch
    exact fun c _ => SetLike.ext fun g => ((F.Z c).model.mem g).symm
  coord := fun _ _ => LinearEquiv.refl ℂ _
  value := fun _ _ _ _ => rfl

end ArthurLines
end PacketCoordinates
end Langlands.Endoscopy.CoTempered
