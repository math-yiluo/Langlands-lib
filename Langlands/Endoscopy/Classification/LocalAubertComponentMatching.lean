import Langlands.Endoscopy.Classification.ComponentCoStage
import Langlands.Endoscopy.Classification.LocalAubertPrescription

/-! Normalized matching for the co-tempered stage on a fixed component table. -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet PacketTable PacketTable.AubertFamily PacketTable.Orbital CoTempered
open scoped Classical PadicField.CanonicalLocalField
universe u v w i g r o a t l b m d

variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.Orbital.Atlas
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {T V : B.Transfers.{u,v,w,i,g,r,o,a}}
    {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k]
    (A : Atlas k T) (e : V = A.table)
    (j : ∀ x s, B.Choice V.transfer x s) (z : Key K)

/-- Require normalized matches only at the representatives changed by this
system, using the actual chart from the atlas installed on the given table. -/
def ChangedCharts : Prop :=
  ∀ t, j z t ≠ V.choice z t →
    ∃ C : Charts k T (A.lower (e ▸ j z t)), C.atlas = A ∧ C.OrderedIdentity

private theorem atLift_ordered {t : Packet.A (B.P z).I} {q : B.Choice T.transfer z t}
    (C : Charts k T q) (same : C.atlas = A) (id : C.OrderedIdentity) :
    ∀ f, B.S.Support (B.P z) t f → ∀ p, (B.endoscopic (A.lift q)).Matches f p →
      B.pointProduct (B.endoscopic (A.lift q)) p = B.pointDistribution (B.P z) (B.packet z) t f := by
  subst A
  exact fun f hf p hp => id f hf p ((C.ord_iff f p).mp hp)

theorem changes (h : A.ChangedCharts e j z) : V.Changes j z := by
  subst V
  intro t ne f hf p hp
  obtain ⟨C, same, id⟩ := h t ne
  exact A.atLift_ordered z C same id f hf p hp

end PacketTable.Orbital.Atlas

namespace LocalSystem
variable {L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W}
    {G : Index (Quadratic W)} {P : StarPlace.{t,u} W}
    {T : (L.table G.extension).Transfers.{u,v,w,i,g,max g (t+1) r,o,a}}
    {ψ : G.Param} {c : G.CoTempered ψ}

private local instance : CharZero P.F.Carrier :=
  Algebra.charZero_of_charZero (Padic P.p) P.F.Carrier

namespace GeometricData
variable (H : GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} L ψ c P)
    (A : Atlas P.F.Carrier T) (e : L.transfer G.extension = A.table)

/-- A further twist at the target must fit into an ordered system of cuts.
Its changes at the exchanged tempered key carry normalized identities. -/
def OrderedSystems : Prop :=
  let V := L.transfer G.extension
  let x := G.key ψ
  let z := (H.U.source x le_rfl c).swap
  ∀ s (q : (L.table G.extension).Choice V.transfer x s), q ≠ V.choice x s →
    ∃ j, j x s = q ∧ OrderedData (V.vary j).row H.M H.ops.operators.models z ∧
      A.ChangedCharts e j z.original

theorem rows_of_systems (ha : H.U.Assigned) (ht : L.row.ComponentTemperedInput G)
    (base : (L.transfer G.extension).PointECR2 (G.key ψ)) (systems : H.OrderedSystems A e) :
    let V := L.transfer G.extension
    ∀ s (q : (L.table G.extension).Choice V.transfer (G.key ψ) s),
      (select V q).row.ECR2 (G.key ψ) := by
  intro V s q
  let x := G.key ψ
  let z := (H.U.source x le_rfl c).swap
  have src := (L.row.componentThrough G ht G.extension z.original le_rfl z.tempered).2.1
  have old := ((localIndex H.ops.endpoint).2.2.2 V z.original).2.1.mpr src
  apply ((localIndex H.ops.endpoint).2.2.2 (select V q) x).2.1.mp
  apply V.point_of_systems x _ (select V q).choice
  intro t p
  by_cases hp : p = V.choice x t
  · exact ⟨V.choice, hp.symm, base⟩
  obtain ⟨j,hj,cuts,extra⟩ := systems t p hp
  have point := V.point_of_changes j z.original old (A.changes e j z.original extra)
  exact ⟨j,hj,(H.ordered_for _ orderedAubert ha ⟨cuts,point⟩).2.1⟩

end GeometricData

variable (L G P) (F : ∀ K, (L.table K).AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} G.degree)

/-- One atlas on the fixed table, covering all choices. Only the geometric
systems and the changed tempered charts can depend on the target. -/
def ComponentTwists : Prop :=
  let B := L.table G.extension
  ∃ (D : B.Transfers.{u,v,w,i,g,max g (t+1) r,o,a}) (A : Atlas P.F.Carrier D)
    (e : L.transfer G.extension = A.table), ∀ ψ, ∀ c : G.CoTempered ψ,
      (∀ s (q : B.Choice D.transfer (G.key ψ) s), A.Covers q) ∧
      ∃ H : GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} L ψ c P,
        H.U = F G.extension ∧ H.OrderedSystems A e

/-- Both character identities on the original table, including the virtual
product and both twisted packet prescriptions for each ordered choice. -/
def ComponentOrbital : Prop :=
  let B := L.table G.extension
  let V := L.transfer G.extension
  (F G.extension).Assigned ∧ ∀ ψ, ∀ c : G.CoTempered ψ,
    (∃ H : GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} L ψ c P,
      H.U = F G.extension ∧ H.Conclusion) ∧
    B.TrivialEndpoint ∧ ConnectedConversion B ∧
    ∀ s (q : B.Choice V.transfer (G.key ψ) s), ∃ J : Charts P.F.Carrier V q,
      J.OnTable ∧ (F G.extension).OrderedPackets V le_rfl c q J

variable (pr : PrincipalReductionStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d,l})
    (geo : L.StageGeometry.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P F)
    (out : (F G.extension).AssignedOutside)
    (twists : L.ComponentTwists.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P F)
include pr geo out twists

theorem component_orbital (ht : L.row.ComponentTemperedInput G)
    (ref : (L.row.transfer G.extension).ReferenceTests G.degree) :
    L.ComponentOrbital.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P F := by
  obtain ⟨ha, chars⟩ := L.characters_on_table G P pr orderedAubert F geo out ht ref
  obtain ⟨D,A,e,cover⟩ := twists
  refine ⟨ha, ?_⟩
  intro ψ c
  obtain ⟨Y,hy,h⟩ := chars ψ c
  obtain ⟨hc,H,same,systems⟩ := cover ψ c
  have assigned : H.U.Assigned := same.symm ▸ ha
  have rows := H.rows_of_systems A e assigned ht h.2.2.1.2.2 systems
  have ep := H.ops.endpoint
  refine ⟨⟨Y,hy,h⟩,ep,connectedConversion _,?_⟩
  intro s q
  let x := G.key ψ
  let V := L.transfer G.extension
  obtain ⟨J,hj⟩ := A.prescribed e ep (hc s) h.2.1.2.1 (rows s) q
  have cl := H.M.models.closed H.endoscopy.twists (L.presents G.extension)
    (select V q) (x := x) (n := G.degree) le_rfl c s
  have he : (select V q).choice x s = q := by simp [select, x]
  change (let p := (select V q).choice x s
          (p.pos.key.G.degree ≤ G.degree ∧ p.pos.key.G.CoTempered p.pos.key.ψ) ∧
          (p.neg.key.G.degree ≤ G.degree ∧ p.neg.key.G.CoTempered p.neg.key.ψ)) at cl
  rw [he] at cl
  obtain ⟨hs,hv⟩ := H.signs.star_virtual
  refine ⟨J,hj,?_⟩
  rw [← same]
  exact H.U.orderedPackets V ep (L.row.componentThrough G ht G.extension) assigned hs hv
    le_rfl c q J hj cl.1 cl.2

/-- Apply the component boundary and generator tests at the current degree. -/
theorem component_orbital_of_letters {C : Comparisons W}
    (below : (L.row.componentClaims C).Below G) (early : L.row.ComponentEarly C G)
    (tests : L.row.TemperedGeneratorTests G) (spans : L.row.OverlapSpans G) :
    L.ComponentOrbital.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P F := by
  obtain ⟨_,_,ht⟩ := L.row.componentBoundary C G below early
  exact L.component_orbital G P F pr geo out twists ht
    (L.row.referenceTests_of_letters G below early tests spans)

end LocalSystem
end Langlands.Endoscopy.Classification
