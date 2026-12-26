import Langlands.Endoscopy.CoTempered.ScalarAssembly
import Langlands.Endoscopy.CoTempered.AubertRestrictionProof
import Langlands.Endoscopy.CoTempered.SwapGeometryProof
import Langlands.Endoscopy.CoTempered.StarTestsProof
import Langlands.Endoscopy.CoTempered.StarLemmasProof
import Langlands.Endoscopy.CoTempered.PacketChartsProof
import Langlands.Endoscopy.CoTempered.ScalarReductionProof

/-! # Proof of the scalar relation from the induction and diagram models -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketCoordinates

universe u g r i o w t v k a l d e h f b j m n s z

/-- Compatibility of every row in range: at the given group from the Aubert
restriction and the dual induction, in smaller degree from the packet input. -/
private theorem compatibleAt (restriction : AubertRestrictionStatement.{t,v,k,i,g,r,o,a,s})
    {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (hp : L.PacketInput G) {K : Option (Quadratic V)}
    (U : PacketTable.AubertFamily.{t,v,k,i,g,r,o,s} (L.table K) G.degree) (ha : U.Assigned)
    (x : Key K) (hx : InRange G x)
    (hd : DualInduction (U.source x hx.bound hx.2) U.J (L.ops K)) :
    (L.ops K).Compatible x := by
  obtain ⟨H, eq, ψ⟩ := x
  subst K
  have loc : H = G ∨ H.degree < G.degree := hx.1
  rcases loc with rfl | lt
  · exact (restriction.2 L H ψ _ U.J (ha _ _ _)).2 hp hd
  · exact (hp.2 H lt ψ).2.1

set_option maxHeartbeats 3500000 in
/-- The scalar relation follows from the statements for Aubert restriction,
swap geometry, one-block tests with their lemmas, packet charts and scalar
reduction. -/
theorem scalarAssemblyOf
    (restriction : AubertRestrictionStatement.{t,v,k,i,g,max g r,o,a,s})
    (swap : SwapGeometryStatement.{t,v,k,i,g,max g r,o,a,s,z,u})
    (tests : StarTestsStatement.{u,g,r,i,o,w,t,v,k,a,l,d,e,h,f,b,j,m,n})
    (lemmas : StarLemmas.{u,g,r,i,o,w,t,v,k,a,l,d,e,h,f,b,j,m,n})
    (charts : PacketChartsStatement.{t,v,k,i,g,max g r,o,a})
    (reduction : ScalarReductionStatement.{t,v,k,i,g,max g r,o,a,s,z,i,u,o,i,max g ((max g r)+1)}) :
    ScalarAssemblyStatement.{u,g,r,i,o,w,t,v,k,a,l,d,e,h,f,b,j,m,n,s,z} := by
  intro V _ _ L G hp ht hb U ha A M ψ c
  let R := L.ops G.extension
  let H : MaximalTests R := DiagramStages.{t,v,k,i,g,max g r,o,a,s,z,i,u} R G U
  have row := swap L G hp ht hb U ha
  have dual : ∀ (x : Key G.extension) (hx : InRange G x),
      DualInduction (U.source x hx.bound hx.2) U.J R := by
    intro x hx
    apply (row x hx.bound hx.2 hx.1).2.1
    intro p
    obtain ⟨Z, _⟩ := M.swap x hx p
    exact ⟨Z⟩
  have top : InRange G (G.key ψ) := ⟨Or.inl rfl, c⟩
  apply reduction L G ψ c U hp ht hb ha (dual _ top)
  refine charts R G H A M.charts M.factors ?_ (G.key ψ) top
  intro x hx
  have info := row x hx.bound hx.2 hx.1
  refine ⟨compatibleAt restriction L G hp U ha x hx (dual x hx), info.1, ?_⟩
  intro p
  obtain ⟨norm, ext⟩ := M.normalized x hx p
  refine ⟨norm, ext, ?_⟩
  intro one N hr S
  obtain ⟨Z, hz⟩ := M.swap x hx p
  obtain ⟨E⟩ := M.diagram x hx p one N hr
  exact info.2.2 p N S one hr Z (hz one) (tests lemmas L G hp p N hx.1 hr E).1

/-- **AGIKMS Theorem 1.10.5(2), scalar part.** On a local system satisfying
the packet, tempered and pairing hypotheses, an assigned Aubert family with
packet coordinates and scalar models gives the scalar relation at every
co-tempered parameter of the group. -/
theorem scalarAssembly : ScalarAssemblyStatement.{u,g,r,i,o,w,t,v,k,a,l,d,e,h,f,b,j,m,n,s,z} :=
  scalarAssemblyOf.{u,g,r,i,o,w,t,v,k,a,l,d,e,h,f,b,j,m,n,s,z}
    aubertRestriction swapGeometry starTests starLemmas packetCharts scalarReduction

end Langlands.Endoscopy.CoTempered
