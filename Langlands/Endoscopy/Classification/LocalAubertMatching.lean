import Langlands.Endoscopy.Classification.LocalAubertChoices
import Langlands.Endoscopy.Classification.OrderedAubertProof
import Langlands.Endoscopy.Classification.PacketMatchingProof

/-! Orbital comparison on the fixed co-tempered packet assignment. -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet PacketTable PacketTable.AubertFamily PacketTable.Orbital CoTempered
open scoped Classical PadicField.CanonicalLocalField
universe u v w i g r o a t l b m d

variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.Orbital
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {D V : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K} {s : Packet.A (B.P x).I}
    {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k]

/-- Both normalized character identities and the two matching comparisons,
in the test spaces of the given transfer table. -/
def Charts.OnTable {q : B.Choice V.transfer x s} (C : Charts k V q) : Prop :=
  (∀ f h, (V.L x).matching (V.L x).principal f h ↔ C.glMatch f h) ∧
  (∀ f, B.S.Support (B.P x) s f → ∀ t : (B.endoscopic q).Tests,
    (B.endoscopic q).Matches f t ↔ C.ordMatch f t) ∧
  Function.Bijective (fun f : {f : B.S.Test (B.P x).group // B.S.Support (B.P x) s f} =>
    C.ord.source f.val) ∧ C.PrincipalIdentity ∧ C.OrderedIdentity

omit [CharZero k] in
theorem Charts.product_eq {q q' : B.Choice V.transfer x s}
    {C : Charts k V q} {C' : Charts k V q'} (h : C.OnTable) (h' : C'.OnTable)
    (f : B.S.Test (B.P x).group) (hf : B.S.Support (B.P x) s f)
    (t : (B.endoscopic q).Tests) (t' : (B.endoscopic q').Tests)
    (hm : C.ordMatch f t) (hm' : C'.ordMatch f t') :
    B.pointProduct (B.endoscopic q) t = B.pointProduct (B.endoscopic q') t' :=
  (h.2.2.2.2 f hf t hm).trans (h'.2.2.2.2 f hf t' hm').symm

namespace Atlas
variable (U : Atlas k D)

/-- A common atlas must have both required entries, with the correct coset. -/
def Covers (c : B.Choice D.transfer x s) : Prop :=
  ∃ C : Charts k D c, C.atlas = U

theorem atLift (ep : B.TrivialEndpoint) {c : B.Choice D.transfer x s}
    (C : Charts k D c) (e : C.atlas = U)
    (h₁ : U.table.row.ECR1 x) (h₂ : (select U.table (U.lift c)).row.ECR2 x) :
    ∃ J : Charts k U.table (U.lift c), J.gl = C.gl ∧ J.ord = C.ord ∧ J.OnTable := by
  subst U
  have h := C.atlas.atChoice ep (C.atlas.lift c) C.gl C.ord C.principalAt C.orderedAt C.component
  exact ⟨Charts.single C.atlas.table (C.atlas.lift c) C.gl C.ord C.component, rfl, rfl,
    h.1, h.2.1, C.source_bijective ep, h.2.2.1.mp h₁, h.2.2.2 h₂⟩

theorem distinguished (e : V = U.table) (ep : B.TrivialEndpoint)
    (hc : U.Covers (D.choice x s)) (h₁ : V.row.ECR1 x) (h₂ : V.row.ECR2 x) :
    ∃ J : Charts k V (V.choice x s), J.OnTable := by
  subst V
  obtain ⟨C, rfl⟩ := hc
  exact ⟨Charts.single C.atlas.table (C.atlas.lift (D.choice x s)) C.gl C.ord C.component,
    C.gl_iff, fun f _ t => C.ord_iff f t, C.source_bijective ep, (C.principal_iff ep).mp h₁,
    C.ordered_of_choice ep rfl h₂⟩

theorem prescribed (e : V = U.table) (ep : B.TrivialEndpoint)
    (hc : ∀ c : B.Choice D.transfer x s, U.Covers c)
    (h₁ : V.row.ECR1 x) (h₂ : ∀ q : B.Choice V.transfer x s, (select V q).row.ECR2 x) :
    ∀ q : B.Choice V.transfer x s, ∃ J : Charts k V q, J.OnTable := by
  have aux := U.allChoices e (x := x) (s := s)
    (fun T q => T.row.ECR1 x → (select T q).row.ECR2 x → ∃ J : Charts k T q, J.OnTable)
    (by
      intro c h h'
      obtain ⟨C, same⟩ := hc c
      obtain ⟨J, _, _, hj⟩ := U.atLift ep C same h h'
      exact ⟨J, hj⟩)
  exact fun q => aux q h₁ (h₂ q)

end Atlas
end PacketTable.Orbital

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W)
    (G : Index (Quadratic W)) (P : StarPlace.{t,u} W)
    (F : ∀ K, (L.table K).AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} G.degree)
    (R : ∀ K, ((F K).transfers (L.transfer K)).Operators)
    (C : Comparisons W)
    (pr : PrincipalReductionStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d,l})
    (geo : (L.extend F R).StageGeometry.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P
      (fun K => (F K).installed))
    (tests : (L.row.transfer G.extension).ReferenceTests G.degree)

private local instance : CharZero P.F.Carrier :=
  Algebra.charZero_of_charZero (Padic P.p) P.F.Carrier

/-- The charts are given at the prescribed embeddings of one template.
Installing its atlas must recover the exact extended transfers. -/
def DistinguishedCharts : Prop :=
  let E := L.extend F R
  ∃ (D : (E.table G.extension).Transfers.{u,v,w,i,g,max g (t+1) r,o,a})
    (U : Atlas P.F.Carrier D), E.transfer G.extension = U.table ∧
    ∀ ψ, G.CoTempered ψ → ∀ s, U.Covers (D.choice (G.key ψ) s)

include pr geo tests in
/-- The same packet, pairing and multiplicity calculation with the
normalized orbital identities at the distinguished ordered embeddings. -/
theorem construct_with_charts (hh : (L.row.claims C).Hypothesis511 G)
    (charts : DistinguishedCharts.{u,v,w,i,g,r,o,a,t,l} L G P F R) :
    let E := L.extend F R
    let B := E.table G.extension
    let V := E.transfer G.extension
    L.ConstructedCharacters G F R ∧ ∀ ψ, G.CoTempered ψ →
      B.TrivialEndpoint ∧ ConnectedConversion B ∧
      ∀ s, ∃ J : Charts P.F.Carrier V (V.choice (G.key ψ) s), J.OnTable := by
  have h := L.construct_of_reference G P F pr orderedAubert R geo tests C hh
  refine ⟨h, ?_⟩
  intro ψ c
  obtain ⟨D,U,e,hc⟩ := charts
  obtain ⟨H,_,_,ep,_⟩ := L.assigned_geometry G P F R C pr orderedAubert geo tests hh ψ c
  have rows := (h ψ c).2.1.2
  exact ⟨ep, connectedConversion _, fun s =>
    U.distinguished e ep (hc ψ c s) rows.1 rows.2⟩

end LocalSystem
end Langlands.Endoscopy.Classification
