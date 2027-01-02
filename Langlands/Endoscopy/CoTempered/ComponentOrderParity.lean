import Langlands.Endoscopy.CoTempered.ComponentColumnTest
import Langlands.Endoscopy.CoTempered.StarInfinitesimal

/-! # Order parity on one component selection -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.Endoscopy.LocalFactor
open scoped Classical
universe u g r i o t v k a l w
set_option maxHeartbeats 3000000

/-- Compare the parity of the two Artin orders with the signs at the
inserted generator and, in odd length, at the selected central generator. -/
def ComponentOrderParity {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {x : Key K} {p : B.Presentation x} {N : p.Counts}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {F : StarCommonField.{u,g,r,i,o,t,v,k,l} B S}
    {j : Fin p.t} {d : (B.packet p.residual).Occ} {X : ComponentStandardRow F p j d}
    {Q : ComponentInducing X} {s : N.Summand ((B.packet p.residual).label d)}
    (Y : ComponentSelection R N Q s) : Prop :=
  let n := artinOrder.{u,u} Q.I.F.F Q.I.F.E Q.I.F.numerator -
    artinOrder.{u,u} Q.I.F.F Q.I.F.E Q.I.F.denominator
  if hg : B.C.goodType (B.P x).group (p.gl Q.I.j) then
    let a := B.sign x (N.matchOcc ⟨d,s⟩) (e (p.places (.inr (⟨Q.I.j,hg⟩,false))))
    if Even Q.I.F.b.val then (Even n ↔ a = 1)
    else ∀ i, Y.T.gen = some i → (Even n ↔ a = B.sign Y.z Y.c (e i))
  else Even n

/-- The combinatorial test is equivalent to the order sign formula. With
infinitesimal matching from the inducing row and cuspidal trace, it also
characterizes the scalar equation and the evidence for the column test. -/
def ComponentOrderParityStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {x : Key K} {p : B.Presentation x} {N : p.Counts}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {F : StarCommonField.{u,g,r,i,o,t,v,k,l} B S}
    {j : Fin p.t} {d : (B.packet p.residual).Occ} {X : ComponentStandardRow F p j d}
    {Q : ComponentInducing X} {s : N.Summand ((B.packet p.residual).label d)}
    (Y : ComponentSelection R N Q s),
    let ambient := B.sign x (N.matchOcc ⟨d,s⟩) (p.component p.flipAll)
    let residual := (StarMember.ofKey B Y.z Y.c).value Y.T.gen
    let z := if Even Q.I.F.b.val then ambient else ambient / residual
    (ComponentOrderParity Y ↔ Q.I.F.orderSign = z) ∧
    ∀ D : B.Duality, (p.residual.G.Tempered p.residual.ψ ∨
      ∃ (I : InfinitesimalData.{t,v,k,w} B.C) (Z : B.AubertRow I p.residual), Z.Assigned D) →
      StarCuspidalTrace D F.P S F.E.segment →
      (ComponentOrderParity Y ↔ ExtendsAtZero Q.I.F.ratio z) ∧
      (ComponentOrderParity Y ↔ ComponentScalarEvidence Y)

end Langlands.Endoscopy.CoTempered
