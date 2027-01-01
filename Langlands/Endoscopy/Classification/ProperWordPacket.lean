import Langlands.Endoscopy.Classification.ProperSections
import Langlands.Endoscopy.Classification.ProperComparison
import Langlands.Endoscopy.Classification.WordDistribution
import Langlands.Endoscopy.Classification.WordPacket
import Langlands.Endoscopy.Classification.OccurrenceSplitting

/-! # Recovering the full word packet from the prescribed proper packet -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

namespace PacketTable.Transfers.Operators
open Presentation
variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p q : B.Presentation x}

/-- Conditions on identity parabolics, including those that reindex the good blocks. -/
structure EmptyCharts (R : D.Operators) (x : Key K) : Prop where
  geometry : R.EmptyGeometry x
  unit : ∀ p : B.Presentation x, p.t = 0 → ∀ c, R.NormalizedUnit p c
  extension : ∀ p : B.Presentation x, p.t = 0 → R.ResidualExtension p

namespace EmptyCharts
variable (E : R.EmptyCharts x)
include E

theorem laws (ht : p.t = 0) : R.ActionLaws p :=
  (E.extension p ht).empty ht (E.unit p ht)

theorem descent (ht : p.t = 0) : R.Descent p := by
  apply (E.laws ht).descent
  intro U hU _ z z' hz hz'
  have eq : p.componentHom (p.word z) = p.componentHom (p.word z') := by
    rw [hz,hz',map_one]
  rw [p.componentHom_word,p.componentHom_word] at eq
  have e : (B.P x).family.centralRelations.mkQ (p.component z) =
      (B.P x).family.centralRelations.mkQ (p.component z') := congrArg Multiplicative.toAdd eq
  rw [E.geometry.value ht (E.laws ht),E.geometry.value ht (E.laws ht)]
  simp only [ECR.Spectrum.distribution,map_add,e]

theorem constant : (B.packet x).ConstantOnFibers :=
  ((E.descent (p := whole B x) rfl).wholeModel E.geometry.wholeModelGeometry).constantOnFibers

end EmptyCharts

/-- Scalar action on all embeddings also holds for repeated labels. -/
theorem ProperModel.scalar (M : R.ProperModel.{u,v,w,i,g,r,o,a} x (B.packet x))
    (E : R.EmptyCharts x) : R.Scalar x := by
  intro p
  rcases Nat.eq_zero_or_pos p.t with h | h
  · obtain ⟨l⟩ := E.geometry.lists p h
    obtain ⟨A,ha⟩ := (E.descent h).models l
    exact ha.acts (fun z f => (E.geometry.value h (E.laws h) z f).symm) E.constant
  obtain ⟨⟨A,_,ha,_⟩,ht⟩ := M.compare p h
  exact ha.acts ht E.constant

/-- Recover the component markings from the given splittings and the word traces. -/
theorem ALIR.properModel (h : R.ALIR x) (unit : B.UnitaryMembers x)
    (laws : ∀ p : B.Presentation x, 0 < p.t → R.ActionLaws p) :
    R.ProperModel.{u,v,w,i,g,r,o,a} x (B.packet x) := by
  refine ⟨unit,fun p hp => ⟨?_,fun z f => (h.2 p z f).1⟩⟩
  obtain ⟨N,⟨split⟩,_⟩ := h.1 p
  let l : R.Lists p := ⟨N.Summand,N.label,split⟩
  obtain ⟨M,hm⟩ := (h.descent (laws p hp)).models l
  obtain ⟨d⟩ := M.marking
  exact ⟨M,d,hm,d.restricts,((componentInduction M).2 d).2.2 (B.packet x) |>.mp
    (hm.compare fun z f => (h.2 p z f).1)⟩

/-- Only one positive presentation needs signed pairs for the converse. -/
theorem ALIR.properPacket (h : R.ALIR x) (unit : B.UnitaryMembers x)
    (h₁ : D.ECR1 x) (h₂ : D.ECR2 x)
    (laws : ∀ p : B.Presentation x, 0 < p.t → R.ActionLaws p)
    (hq : 0 < q.t) (pairs : B.C.kind (B.P x).group = .evenO → R.SignedPairs q) :
    R.ProperPacket.{u,v,w,i,g,r,o,a} x (R.sectionValue q) (B.packet x) := by
  have M := ALIR.properModel.{u,v,w,i,g,r,o,a} h unit laws
  have eq := ProperModel.distribution.{u,v,w,i,g,r,o,a} M hq
  refine ⟨⟨fun s f _ => eq s f,?_⟩,unit,h₁,h₂,M.compare⟩
  intro he s f hf
  obtain ⟨χ,hz,hχ,cov⟩ := pairs he
  let b := (B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur)
  have e := congrArg ((B.P x).family.evenDet hz) (q.classWord_spec b)
  change (B.P x).family.det _ = (B.P x).family.det (s + (B.P x).sArthur) at e
  rw [map_add,ECR.Parameter.det_sArthur,add_zero] at e
  exact (eq s f).trans (cov.vanish (h.descent (laws q hq)) hχ (q.classWord b) f (by rwa [e]))

end PacketTable.Transfers.Operators

namespace LocalSystem
open PacketTable.Transfers.Operators
variable {L : LocalSystem.{u,v,w,i,g,max g r,o,a} W} {G : Index (Quadratic W)} {ψ : G.Param}
    {q : (L.table G.extension).Presentation (G.key ψ)}

theorem word_of_proper (endpoint : ∀ K, (L.table K).TrivialEndpoint)
    (E : (L.row.ops G.extension).EmptyCharts (G.key ψ))
    (P : (L.row.ops G.extension).ProperPacket.{u,v,w,i,g,r,o,a} (G.key ψ)
      ((L.row.ops G.extension).sectionValue q) ((L.table G.extension).packet (G.key ψ))) :
    L.WordPacket G ψ := by
  let B := L.table G.extension
  let x := G.key ψ
  have M : (L.row.ops G.extension).ProperModel.{u,v,w,i,g,r,o,a} x (B.packet x) :=
    ⟨P.unitary,P.compare⟩
  have scalar := ProperModel.scalar.{u,v,w,i,g,r,o,a} M E
  have hp : B.Paired x := ⟨L.presents _ x,fun j s =>
    PacketTable.character_sign (B := B) (P := B.P x) ((B.packet x).pairing j) s⟩
  have rel : L.row.Relations G ψ := ⟨⟨hp,P.ecr1,P.ecr2⟩,
    (L.row.ops G.extension).alir_of_scalar localIntertwining P.ecr2 scalar⟩
  exact ⟨(L.relations_row endpoint G ψ).mp rel,rel,E.constant,scalar,fun _ => P.unitary,
    fun _ _ _ => P.unitary⟩

/-- In the mixed range the existence of the reference presentation triggers
exactly the unitarity clause needed to recover the proper packet. -/
theorem word_iff_proper (endpoint : ∀ K, (L.table K).TrivialEndpoint)
    (hn : ¬ G.Tempered ψ) (hc : ¬ G.CoTempered ψ)
    (E : (L.row.ops G.extension).EmptyCharts (G.key ψ))
    (laws : ∀ p : (L.table G.extension).Presentation (G.key ψ), 0 < p.t →
      (L.row.ops G.extension).ActionLaws p)
    (hq : 0 < q.t)
    (pairs : (L.table G.extension).C.kind ((L.table G.extension).P (G.key ψ)).group = .evenO →
      (L.row.ops G.extension).SignedPairs q) :
    L.WordPacket G ψ ↔ (L.row.ops G.extension).ProperPacket.{u,v,w,i,g,r,o,a} (G.key ψ)
      ((L.row.ops G.extension).sectionValue q) ((L.table G.extension).packet (G.key ψ)) := by
  refine ⟨fun W => ?_,word_of_proper.{u,v,w,i,g,r,o,a} endpoint E⟩
  exact ALIR.properPacket.{u,v,w,i,g,r,o,a} W.relations.2 (W.mixed hn hc ⟨q,hq⟩)
    W.relations.1.2.1 W.relations.1.2.2 laws hq pairs

end LocalSystem
end Langlands.Endoscopy.Classification
