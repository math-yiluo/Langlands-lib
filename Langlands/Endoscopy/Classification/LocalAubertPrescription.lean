import Langlands.Endoscopy.Classification.AubertAtKey
import Langlands.Endoscopy.Classification.LocalAubertTwists

/-! The two actual twisted packets in the co-tempered orbital identity. -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet PacketTable PacketTable.AubertFamily PacketTable.Orbital CoTempered
open scoped Classical PadicField.CanonicalLocalField
universe u v w i g r o a t l b m d

variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.AubertFamily
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)
    {x : Key K} {s : Packet.A (B.P x).I}

/-- A side uses the packet at its actual twisted key, with the sign
of the multiset before twisting and the subgroup index of the side. -/
def SidePacket {M : Multiset B.C.Block} (p : B.Side x M)
    (hp : p.key.G.degree ≤ n ∧ p.key.G.CoTempered p.key.ψ) : Prop :=
  (U.source p.key hp.1 hp.2).Prescribed U.J ∧ (B.packet p.key).MultiplicityFree ∧
  ∀ t : B.S.ConnectedTest p.factor.param.group,
    B.pointDistribution p.factor.param (p.eq ▸ B.packet p.key) 0 t.val =
      U.R.beta M * U.pointSideSum p hp t

variable (V : B.Transfers.{u,v,w,i,g,r,o,a})
    (ep : B.TrivialEndpoint) (ht : V.row.TemperedThrough n)
    (ha : U.Assigned) (hs : U.Star) (hv : U.Virtual)

include ep ht ha hs hv in
theorem sidePacket (hx : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    {M : Multiset B.C.Block} (p : B.Side x M)
    (hp : p.key.G.degree ≤ n ∧ p.key.G.CoTempered p.key.ψ) : U.SidePacket p hp := by
  let X := U.source p.key hp.1 hp.2
  have a := ha p.key hp.1 hp.2
  have b := hs p.key hp.1 hp.2
  have v := hv p.key hp.1 hp.2
  refine ⟨X.prescribed_of_assignment U.J a b v, X.free_of_assignment U.J a
    (ht X.swap.original hp.1 X.swap.tempered).2.2, ?_⟩
  intro t
  have side := U.sideIdentity p hp hx c (hs x hx c) (hv x hx c) a b v t
  rw [((localIndex.{u,v,w,i,g,r,o,a} ep).2.1 _ _).2, side,
    U.pointSideSum_eq p hp ep, mul_left_comm]

variable {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]

/-- Visible signs of both factors and the virtual identity on the
normalized matches of this particular ordered embedding. -/
def OrderedPackets (hx : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    (q : B.Choice V.transfer x s) (J : Charts k V q) : Prop :=
  ∃ (hp : q.pos.key.G.degree ≤ n ∧ q.pos.key.G.CoTempered q.pos.key.ψ)
    (hn : q.neg.key.G.degree ≤ n ∧ q.neg.key.G.CoTempered q.neg.key.ψ),
    U.SidePacket q.pos hp ∧ U.SidePacket q.neg hn ∧
    ∀ f, B.S.Support (B.P x) s f → ∀ t, J.ordMatch f t →
      (U.source x hx c).pointSum U.J s f =
        U.pointSideSum q.pos hp t.1 * U.pointSideSum q.neg hn t.2

include ep ht ha hs hv in
theorem orderedPackets (hx : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    (q : B.Choice V.transfer x s) (J : Charts k V q) (hj : J.OnTable)
    (hp : q.pos.key.G.degree ≤ n ∧ q.pos.key.G.CoTempered q.pos.key.ψ)
    (hn : q.neg.key.G.degree ≤ n ∧ q.neg.key.G.CoTempered q.neg.key.ψ) :
    U.OrderedPackets V hx c q J := by
  have pos := U.sidePacket V ep ht ha hs hv hx c q.pos hp
  have neg := U.sidePacket V ep ht ha hs hv hx c q.neg hn
  refine ⟨hp, hn, pos, neg, ?_⟩
  intro f hf t hm
  let X := U.source x hx c
  have nz (M : Multiset B.C.Block) : U.R.beta M ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ (mul_ne_zero (nz ((B.P x).plus s)) (nz ((B.P x).minus s)))
  have product : B.pointProduct (B.endoscopic q) t =
      (U.R.beta ((B.P x).plus s) * U.R.beta ((B.P x).minus s)) *
        (U.pointSideSum q.pos hp t.1 * U.pointSideSum q.neg hn t.2) := by
    exact (congrArg₂ (· * ·) (pos.2.2 t.1) (neg.2.2 t.2)).trans (mul_mul_mul_comm _ _ _ _)
  rw [← product, hj.2.2.2.2 f hf t hm, ((localIndex.{u,v,w,i,g,r,o,a} ep).2.1 _ _).1,
    X.distribution_eq U.J (ha _ hx c) (hs _ hx c) (hv _ hx c) s f hf,
    X.correction_mul U.J (hs _ hx c) (hv _ hx c), X.pointSum_eq ep, mul_left_comm]

end PacketTable.AubertFamily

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
    (inputs : TwistInputs.{u,v,w,i,g,r,o,a,t,l,b,m,d} L G P F R)
    (charts : TwistCharts.{u,v,w,i,g,r,o,a,t,l} L G P F R)

include pr geo tests inputs charts

theorem ordered_packets (hh : (L.row.claims C).Hypothesis511 G)
    (ψ : G.Param) (c : G.CoTempered ψ) :
    let E := L.extend F R
    let B := E.table G.extension
    let V := E.transfer G.extension
    let x := G.key ψ
    ∀ s (q : B.Choice V.transfer x s),
      ∃ J : Charts P.F.Carrier V q, J.OnTable ∧
        (F G.extension).installed.OrderedPackets V le_rfl c q J := by
  intro E B V x s q
  have h := L.construct_all_twists G P F R C pr geo tests inputs charts hh
  obtain ⟨J,hj⟩ := (h.2 ψ c).2.2 s q
  obtain ⟨H,same,ha,ep,_⟩ := L.assigned_geometry G P F R C pr orderedAubert geo tests hh ψ c
  obtain ⟨hs,hv⟩ := H.signs.star_virtual
  have ht := E.row.temperedThrough G ((L.extend_tempered F R G).mpr
    ((L.row.boundary C G).2.1.mp hh)) G.extension
  have cl := H.M.models.closed H.endoscopy.twists (E.presents G.extension)
    (select V q) (x := x) (n := G.degree) le_rfl c s
  have he : (select V q).choice x s = q := by
    unfold select
    simp
  change (let d := (select V q).choice x s
          (d.pos.key.G.degree ≤ G.degree ∧ d.pos.key.G.CoTempered d.pos.key.ψ) ∧
          (d.neg.key.G.degree ≤ G.degree ∧ d.neg.key.G.CoTempered d.neg.key.ψ)) at cl
  rw [he] at cl
  refine ⟨J, hj, ?_⟩
  rw [← same]
  exact H.U.orderedPackets V ep ht ha hs hv le_rfl c q J hj cl.1 cl.2

/-- Specify the split and its induced embedding before choosing any
occurrence types at the twisted keys. -/
theorem prescribed_split (hh : (L.row.claims C).Hypothesis511 G)
    (ψ : G.Param) (c : G.CoTempered ψ) :
    let E := L.extend F R
    let B := E.table G.extension
    let V := E.transfer G.extension
    let x := G.key ψ
    ∀ s (p : (B.P x).Split s) (y z : Key G.extension)
      (hp : (B.P y).group = p.pos.param.group) (hn : (B.P z).group = p.neg.param.group)
      (bp : (B.P y).blocks = p.pos.param.blocks) (bn : (B.P z).blocks = p.neg.param.blocks)
      (e : V.transfer.Embedding (B.P x).group p.pos.param.group p.neg.param.group)
      (he : V.transfer.induced _ _ _ p.pos.eta p.neg.eta e),
      let q := prescribe V p y z hp hn bp bn e he
      q.pos.key = y ∧ q.neg.key = z ∧
      q.pos.factor.eta = p.pos.eta ∧ q.neg.factor.eta = p.neg.eta ∧
      y.G.degree + z.G.degree = G.degree ∧
      ((B.P x).family.centralRelations.mkQ s ≠ 0 →
        y.G.degree < G.degree ∧ z.G.degree < G.degree) ∧
      ∃ J : Charts P.F.Carrier V q, J.OnTable ∧
        (F G.extension).installed.OrderedPackets V le_rfl c q J := by
  intro E B V x s p y z hp hn bp bn e he q
  have dim := (localFactors B).2.2 (select V q) x s
  have sel : (select V q).choice x s = q := by unfold select; simp
  rw [sel] at dim
  exact ⟨rfl, rfl, rfl, rfl, dim.1, dim.2.1,
    L.ordered_packets G P F R C pr geo tests inputs charts hh ψ c s q⟩

end LocalSystem
end Langlands.Endoscopy.Classification
