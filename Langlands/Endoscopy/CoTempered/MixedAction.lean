import Langlands.Endoscopy.CoTempered.MixedRealization
import Langlands.Endoscopy.Classification.ActsOfALIRStatement

/-! # The smaller induction and its paired constituent in AGIKMS §7.6 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketTable.Transfers.Operators
open scoped Classical

universe u v w i g r o a z

/-- Realization of the extended intertwiners through a finite group. -/
def MixedFiniteAction {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) : Prop :=
  ∃ (Y : Type i) (_ : Group Y) (_ : Finite Y) (word : p.Word → Y),
    ∀ c : p.Class, ∃ A : Y →* Module.End ℂ _, ∀ u, (R.selfMap p u c).toLinearMap = A (word u)

/-- The original presentation `p` of the smaller induction and the presentation
`q` on its Aubert dual side. The GL induction inside the standard modules is `h`. -/
structure MixedAction {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x y t : Key K} (p : B.Presentation x) (N : p.Counts)
    (q : B.Presentation y) (H : q.Counts) (h : B.Presentation t) (L : h.Counts)
    {Z : Type z} (M : MixedBlocks Z) where
  J : MixedAubert.Comparison p N q H
  F : MixedHead.Family B h.residual q.residual
  V : MixedHead.Family B t y
  d : Key K
  e : Key K
  T : MixedHead.Comparison h.residual q.residual d D M F
  U : MixedHead.Comparison t y e D { M with base := M.extend M.base } V
  modules : MixedRealization.Data R q h L d M F T V
  tempD : B.TemperedMembers d
  pairedD : B.Paired d
  tempE : B.TemperedMembers e
  pairedE : B.Paired e
  independent₀ : B.Independent q.residual
  independent : B.Independent y
  transfer₀ : D.ECR2 q.residual
  transfer : D.ECR2 y
  inner : R.Realizes h L
  dual : R.Realizes q H
  realize : R.Realizes p N
  paired : B.Paired x
  characters : B.Independent x
  ecr : D.ECR2 x
  alir : R.ALIR x
  order : MixedFiniteAction.{u,v,w,i,g,r,o,a} R p

/-- On the smaller induction (A-LIR) yields the scalar actions. When the
residual dual is a mixed head, its induced constituents have singleton dual
fibers and the dual signs come from the inner tempered induction. -/
def MixedActionStatement : Prop :=
  MixedHeadStatement.{u,v,w,i,g,r,o,a,z} → MixedRealizationStatement.{u,v,w,i,g,r,o,a,z} →
  MixedAubertStatement.{u,v,w,i,g,r,o,z,i,o,o,o,o} →
  FiniteActionOrderStatement.{u,v,w,i,g,r,o,a,i} → ActsOfALIRStatement.{u,v,w,i,g,r,o,a} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x y t : Key K} (p : B.Presentation x) (N : p.Counts)
    (q : B.Presentation y) (H : q.Counts) (h : B.Presentation t) (L : h.Counts)
    {Z : Type z} (M : MixedBlocks Z) (C : MixedAction R p N q H h L M),
    R.Acts p N ∧ N.MultiplicityFree ∧ N.Disjoint ∧
    ∀ (j : N.Occ) (i : (B.packet h.residual).Occ),
      C.J.residual ((B.packet p.residual).label j.1) = C.F.quotient i →
      ∃ (k : (B.packet y).Occ) (l : L.Summand ((B.packet h.residual).label i)),
        (B.packet y).label k = C.J.ambient ((B.packet x).label (N.matchOcc j)) ∧
        (B.packet y).multiplicity ((B.packet y).label k) = 1 ∧
        (B.packet y).label k = C.V.quotient (L.matchOcc ⟨i,l⟩) ∧
        ∀ s, B.sign y k s = B.sign t (L.matchOcc ⟨i,l⟩) (C.U.erase s)

end Langlands.Endoscopy.CoTempered
