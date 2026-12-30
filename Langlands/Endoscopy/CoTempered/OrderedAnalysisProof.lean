import Langlands.Endoscopy.CoTempered.OrderedAnalysis
import Langlands.Endoscopy.CoTempered.ArthurPacketOperatorsProof
import Langlands.Endoscopy.Classification.SignedActionApplicationProof
import Langlands.Endoscopy.Classification.LeviSignedTraceProof

/-! # From signed Levi actions and rational comparisons to ordered packet data -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates PacketTable.Transfers
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open LocalGroup.OrderedOrbits Aubert.General.RationalPointFamily OrderedSwap
open scoped Classical

universe t v k i g r o a l f b d s z

namespace OrderedAnalysis
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}

set_option maxHeartbeats 2000000 in
/-- Combine the unpaired laws with extension multiplicativity on each support class. -/
private theorem normalize {B : PacketTable.{t,v,k,i,g,r,o} K}
    {T : B.Transfers.{t,v,k,i,g,r,o,a}} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {A : StarCommonField.{g,g,r,i,o,t,v,k,l} B S} {R : T.Operators}
    {x : Key K} {p : B.Presentation x}
    (he : T.ECR2 p.residual) (hm : (B.packet p.residual).MultiplicityFree)
    (H : ArthurPresentation.{g,t,v,k,i,g,r,o,a,l,f,b} A R p) : Normalized R p := by
  obtain ⟨⟨na, unpaired⟩, θ, T₀, F, ht, hl, hp⟩ := H
  obtain ⟨U, hu⟩ := R.linear.exists_twists p θ T₀
  have lifts : R.SignedLifts p U := by
    intro w m
    unfold PacketTable.GeneralLinear.Twists.conjugate
    rw [hu.1]
    exact hl w m
  have inv : ∀ j, Function.Involutive (U.θ (p.gl j)) := by
    rw [hu.1]
    exact ht
  intro c
  obtain ⟨Z, J, _⟩ := unpaired c
  obtain ⟨unit, natural, comp⟩ := arthurPacketRealized Z J
  obtain ⟨k, hk⟩ := c.property
  have eq : (B.packet p.residual).toSupport k = c := Subtype.ext hk
  -- Multiplicity freeness identifies every occurrence over c with k.
  have act := Operators.leviSignedTrace R p U F lifts inv he (hp U hu) c k eq
    (fun j hj => congrArg _ (hm (congrArg Subtype.val (hj.trans eq.symm))))
  exact ⟨unit, ⟨Operators.GenericRealization.translates Z, natural, comp⟩, act.2.2.2⟩

private theorem tempered (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (ht : L.ComponentTemperedInput G)
    (x : Key K) (hx : x.G.degree ≤ G.degree) (temp : x.G.Tempered x.ψ) :
    (L.transfer K).ECR2 x ∧ ((L.table K).packet x).MultiplicityFree := by
  obtain ⟨H, e, ψ⟩ := x
  subst K
  have h := ht H hx ψ temp
  exact ⟨h.1.2.2, fun _ _ e => h.2.2.1.1 (Subtype.ext e)⟩

private theorem compatible (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (hp : L.PacketInput G)
    (x : Key K) (hx : x.G = G ∨ x.G.degree < G.degree) (temp : x.G.Tempered x.ψ) :
    (L.ops K).Compatible x := by
  obtain ⟨H, e, ψ⟩ := x
  subst K
  change H = G ∨ H.degree < G.degree at hx
  rcases hx with rfl | lt
  · exact (hp.1 _ temp).2.1
  · exact (hp.2 H lt _).2.1

variable (D : Lemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z})
    (L : LocalSystem.{t,v,k,i,g,max (g+1) r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}
    (A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} (L.table G.extension) S)
    (I : Reflections.{t,v,k,i,g,max (g+1) r,o} (L.table G.extension))

set_option maxHeartbeats 4000000 in
include D I in
/-- Normalize the original presentation using the tempered branch of the Levi row. -/
private theorem original (hp : L.PacketInput G) (ht : L.ComponentTemperedInput G)
    (hb : (L.table G.extension).TrivialEndpoint)
    (even : ∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      (L.table G.extension).EvenAction x)
    {x : Key G.extension} (hx : x.G.degree ≤ G.degree) (q : (L.table G.extension).Presentation x)
    (temp : q.residual.G.Tempered q.residual.ψ)
    (J : OrderedLifts.Realization.{g,t,v,k,i,g,max (g+1) r,o,a,l,f,b,d,z}
      A (L.ops G.extension) q) : Normalized (L.ops G.extension) q := by
  obtain ⟨N, _⟩ := D.lifts.2 D.orbital D.transfer D.matching L G hp hx A (L.ops _) q J
  obtain ⟨T⟩ := D.normalization.2 D.orbital D.matching hb A (L.ops _) q N I
  have hq := (residualBound q).trans hx
  obtain ⟨he, hm⟩ := tempered L G ht q.residual hq temp
  have row : OrderedLevi.Row.{t,v,k,i,g,max (g+1) r,o,s,g} (L.table G.extension) q.residual
      (shift.{t,v,k,i,g,max (g+1) r,o} I q.residual) := by
    refine ⟨fun h s => dite_eq_right h, Or.inl ⟨temp, hm, ?_⟩⟩
    intro ho
    obtain ⟨_, w, _, _, act⟩ := even q.residual hq temp ho.1
    exact ⟨I _ ho, w, act, fun s => dite_eq_left ho⟩
  have H := D.levi D.image D.lifting A (L.ops _) q hb he T.unpaired
    ⟨T.θ, T.T, T.F, T.involution, T.lift, _, row, T.Y, T.geometry, T.orbit⟩
  exact normalize he hm H.1

end OrderedAnalysis

open OrderedAnalysis

set_option maxHeartbeats 5000000 in
/-- Compare on the assigned residual labels and the given packet duality. -/
theorem orderedAnalysis : OrderedAnalysisStatement.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} := by
  intro D V _ _ L G hp ht hb even Λ S A U ha M I H
  refine ⟨H.duality, H.cuts, ?_, H.operators, ?_⟩
  · intro x h co h'
    obtain ⟨hr, terms⟩ := H.terminal x h co h'
    exact D.terminal.2 (U.source x h co).swap hr (I x h') (M _) terms
  intro x hx p co X Y q hsize h blocks
  obtain ⟨cmp, lifts⟩ := H.pairs x hx p co q hsize h blocks
  refine ⟨?_, lifts⟩
  -- Specialize the comparisons to a single assignment before splitting into cases.
  obtain ⟨e₀, he⟩ : ∃ e₀, AssignedBy Y U.J e₀ :=
    ha p.residual ((residualBound p).trans hx.bound) co
  have dual : (M ((L.table G.extension).P x).group).dual =
      U.J.dual ((L.table G.extension).P x).group := by
    rw [H.duality]
    rfl
  rcases cmp e₀ he with ⟨h', views⟩ | conn
  · have hc := OrderedAnalysis.compatible L G hp X.swap.original hx.1 X.swap.tempered
    exact (D.descent.2 D.images X U.J p Y q (L.ops _) h e₀ (I x h') (M _) dual hc
      he.1 views).2
  · let H₀ := A.P.F.canonicalTopologicalData
    let := H₀.topology
    let := H₀.valuativeRel
    let := H₀.localField
    obtain ⟨na, E, hc, hd, views⟩ := conn
    refine D.connected D.ordinary D.involutive D.opposite X U.J p Y q (L.ops _) h e₀
      E hc (hd.trans dual) he.1 ?_ views
    intro one
    obtain ⟨J⟩ := lifts one
    have temp : q.residual.G.Tempered q.residual.ψ := by
      rw [h]
      exact Y.swap.tempered
    exact OrderedAnalysis.original D L G A I hp ht hb even (x := X.swap.original)
      hx.bound q temp J

end Langlands.Endoscopy.CoTempered
