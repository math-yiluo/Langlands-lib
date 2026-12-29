import Langlands.Endoscopy.Classification.ProperAlignedPair

/-! # Ordinary constant terms for the two ordered factors -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Packet.BlockProjection HarmonicAnalysis SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x y : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}
    {s : A (B.P x).I} {t : A (B.P y).I} {b : B.C.Block}

namespace Transfers.Operators

/-- Ordinary chart at the operator model for a positive presentation. -/
structure SliceChart (R : D.Operators) {x : Key K} (p : B.Presentation x) where
  hp : 0 < p.t
  [nonarch : NonarchimedeanGroup (B.group x).X]
  [countable : SecondCountableTopology (B.group x).X]
  [gl : ∀ j, SecondCountableTopology (R.linear.group (B.C.dim ((p.proper hp).gl j))).X]
  [residual : SecondCountableTopology (B.group (p.proper hp).residual).X]
  chart : (p.proper hp).OriginChart R.linear (R.model p)

namespace SliceChart
variable {p : B.Presentation x} (C : SliceChart.{u,v,w,i,g,r,o,a} R p)

def descend (f : B.S.Test (B.P x).group) : B.S.Test (B.P p.residual).group :=
  letI := C.nonarch
  letI := C.countable
  letI := C.gl
  C.chart.fullResidual f

def slice (h : B.S.ConnectedTest (B.P x).group) : B.S.ConnectedTest (B.P p.residual).group :=
  letI := C.nonarch
  letI := C.countable
  letI := C.gl
  C.chart.slice C.chart.inducingCharacter h

def step (e : y = p.residual) (hr : ∃ N, R.Realizes p N) : FactorStep.{u,v,w,i,g,r,o} B x y where
  p := p.proper C.hp
  lower := e
  T := R.linear
  P := R.model p
  nonarch := C.nonarch
  countable := C.countable
  gl := C.gl
  residual := C.residual
  chart := C.chart
  assigned := ((p.proper C.hp).realizes_iff R.linear (R.model p)).mp hr

end SliceChart
end Transfers.Operators

namespace Transfers
namespace FactorPair
open PacketTable.Transfers.Operators
variable (A : D.FactorPair s t b)

/-- Contract against the inducing character on the growing side, and
transport the opposite test by equality of keys. -/
def send : SliceChart.{u,v,w,i,g,r,o,a} R A.presentation → (D.E x s).Tests → (D.E y t).Tests :=
  match A with
  | .pos _ _ e _ k => fun C h =>
      ⟨(D.choice y t).pos.fromKey e (C.slice ((D.choice x s).pos.atKey rfl h.1)),
       Side.carry.{u,v,w,i,g,r,o} (D.choice x s).neg (D.choice y t).neg k h.2⟩
  | .neg _ _ e _ k => fun C h =>
      ⟨Side.carry.{u,v,w,i,g,r,o} (D.choice x s).pos (D.choice y t).pos k h.1,
       (D.choice y t).neg.fromKey e (C.slice ((D.choice x s).neg.atKey rfl h.2))⟩

theorem ordered_step (C : SliceChart.{u,v,w,i,g,r,o,a} R A.presentation)
    (hr : ∃ N, R.Realizes A.presentation N) :
    ∃ S : OrderedStep.{u,v,w,i,g,r,o,a} D s t, S.side = A.side ∧ S.send = A.send C := by
  cases A with
  | pos q _ e _ k => exact ⟨.pos (C.step e hr) k,rfl,rfl⟩
  | neg q _ e _ k => exact ⟨.neg k (C.step e hr),rfl,rfl⟩

theorem value (C : SliceChart.{u,v,w,i,g,r,o,a} R A.presentation)
    (hr : ∃ N, R.Realizes A.presentation N)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (h : (D.E x s).Tests) : (D.E x s).value h = (D.E y t).value (A.send C h) := by
  obtain ⟨S,_,he⟩ := A.ordered_step C hr
  rw [← he]
  exact S.value ord h

end FactorPair
namespace Operators

theorem FactorDescent.of_pair {p : B.Presentation x}
    (C : SliceChart.{u,v,w,i,g,r,o,a} R p) (A : D.FactorPair s (project p.keep s) b)
    (T : SliceChart.{u,v,w,i,g,r,o,a} R A.presentation) (hs : p.Together s A.side)
    (lower : ∀ z : Key K, z.G.Smaller x.G → R.Compatible z)
    (top : (B.P x).family.centralRelations.mkQ s = 0 → A.key.G.degree = x.G.degree →
      ∃ N, R.Realizes A.presentation N)
    (hm : ∀ f, B.S.Support (B.P x) s f → ∀ h, (D.E x s).Matches f h →
      (D.E p.residual (project p.keep s)).Matches (C.descend f) (A.send T h)) :
    FactorDescent.{u,v,w,i,g,r,o,a} R x s := by
  obtain ⟨S,he,hS⟩ := A.ordered_step T (A.realizes R lower top)
  refine ⟨p,C.hp,C.nonarch,C.countable,C.gl,C.residual,C.chart,S,he.symm ▸ hs,?_⟩
  intro f hf h hh
  rw [hS]
  exact hm f hf h hh

end Operators
end Transfers
end Langlands.Endoscopy.Classification.PacketTable
