import Langlands.Endoscopy.Classification.LocalAubertComponentMatching
import Langlands.Endoscopy.Classification.LocalPlaneTraces
import Langlands.Endoscopy.Classification.RepresentativeExchange

/-! Recover the ordered identities for changes of tempered twist by principal transfer. -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet PacketTable PacketTable.AubertFamily PacketTable.Orbital CoTempered
open scoped Classical PadicField.CanonicalLocalField
universe u v w i g r o a t l b m d
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {T V : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K} {s : A (B.P x).I}
    {n : ℕ}

theorem Side.PrincipalLink.point {M N : Multiset B.C.Block} {p : B.Side x M} {q : B.Side x N}
    {h : B.S.ConnectedTest p.factor.param.group} {j : B.S.ConnectedTest q.factor.param.group}
    (link : p.PrincipalLink V q h j) (hp : V.PointECR1 p.key) (hq : V.PointECR1 q.key) :
    B.pointDistribution p.factor.param (p.eq ▸ B.packet p.key) 0 h.val =
    B.pointDistribution q.factor.param (q.eq ▸ B.packet q.key) 0 j.val := by
  obtain ⟨b,c,hb,hc,e⟩ := link
  rw [p.point_atKey rfl h, q.point_atKey rfl j]
  exact (hp b _ hb).symm.trans (e.trans (hq c _ hc))

/-- The two principal relations at a tempered split use the weak degree
bound, including the trivial class and the zero-dimensional factor. -/
theorem Transfers.tempered_principal_pair (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (ep : B.TrivialEndpoint) (hp : ∀ y, B.Presents y) (ht : D.row.TemperedThrough n)
    (le : x.G.degree ≤ n) (temp : x.G.Tempered x.ψ) (q : B.Choice D.transfer x s) :
    D.PointECR1 q.pos.key ∧ D.PointECR1 q.neg.key := by
  have dim := ((localFactors B).2.2 (select D q) x s).1
  have eq : (select D q).choice x s = q := by simp [select]
  rw [eq] at dim
  have e := Generic.split_blocks (P := B.P x) s
  have pos := q.pos.tempered_of_le (by rw [← e]; exact le_self_add) hp temp
  have neg := q.neg.tempered_of_le (by rw [← e]; exact le_add_self) hp temp
  have h : q.pos.key.G.degree + q.neg.key.G.degree ≤ n := dim.trans_le le
  exact ⟨((localIndex ep).2.2.2 D _).1.mpr (ht _ (Nat.le_of_add_right_le h) pos).1,
    ((localIndex ep).2.2.2 D _).1.mpr (ht _ (Nat.le_of_add_left_le h) neg).1⟩

namespace Orbital.Atlas
variable {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k]
    (A : Atlas k T) {q : B.Choice T.transfer x s}

/-- Each changed matching pair has a matching pair for the original choice
against the very same supported test, with equal principal traces on each side. -/
def Linked (C : Charts k T q) : Prop :=
  ∃ J : Charts k T (T.choice x s), J.atlas = A ∧
    ∀ f, B.S.Support (B.P x) s f → ∀ h, C.ordMatch f h →
      ∃ p, J.ordMatch f p ∧
        q.pos.PrincipalLink A.table (T.choice x s).pos h.1 p.1 ∧
        q.neg.PrincipalLink A.table (T.choice x s).neg h.2 p.2

theorem ordered_of_linked (ep : B.TrivialEndpoint) (hp : ∀ y, B.Presents y)
    (ht : A.table.row.TemperedThrough n) (le : x.G.degree ≤ n) (temp : x.G.Tempered x.ψ)
    (C : Charts k T q) (links : A.Linked C) : C.OrderedIdentity := by
  obtain ⟨J,hJ,link⟩ := links
  subst A
  have old := J.ordered_of_choice ep rfl (ht x le temp).2.1
  have u := J.atlas.table.tempered_principal_pair ep hp ht le temp (J.atlas.lift q)
  have v := J.atlas.table.tempered_principal_pair ep hp ht le temp (J.atlas.lift (T.choice x s))
  intro f hf h hm
  obtain ⟨p,hm',pos,neg⟩ := link f hf h hm
  exact (congrArg₂ (· * ·) (pos.point u.1 v.1) (neg.point u.2 v.2)).trans (old f hf p hm')

variable (e : V = A.table) (j : ∀ y t, B.Choice V.transfer y t) (z : Key K)

def LinkedChanges : Prop :=
  ∀ t, j z t ≠ V.choice z t →
    ∃ C : Charts k T (A.lower (e ▸ j z t)), C.atlas = A ∧ A.Linked C

theorem changedCharts_of_links (ep : B.TrivialEndpoint) (hp : ∀ y, B.Presents y)
    (ht : V.row.TemperedThrough n) (le : z.G.degree ≤ n) (temp : z.G.Tempered z.ψ)
    (links : A.LinkedChanges e j z) : A.ChangedCharts e j z := by
  subst V
  intro t ne
  obtain ⟨C,same,h⟩ := links t ne
  exact ⟨C,same,A.ordered_of_linked ep hp ht le temp C h⟩

end Orbital.Atlas
end PacketTable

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

/-- The systems of cuts at the co-tempered key, with matching and principal
comparison data for every change at its exchanged tempered key. -/
def LinkedSystems : Prop :=
  let V := L.transfer G.extension
  let x := G.key ψ
  let z := (H.U.source x le_rfl c).swap
  ∀ s (q : (L.table G.extension).Choice V.transfer x s), q ≠ V.choice x s →
    ∃ j, j x s = q ∧ OrderedData (V.vary j).row H.M H.ops.operators.models z ∧
      A.LinkedChanges e j z.original

theorem orderedSystems_of_links (ht : L.row.ComponentTemperedInput G)
    (links : H.LinkedSystems A e) : H.OrderedSystems A e := by
  let z := (H.U.source (G.key ψ) le_rfl c).swap
  intro s q ne
  obtain ⟨j,hj,cuts,h⟩ := links s q ne
  exact ⟨j,hj,cuts,A.changedCharts_of_links e j z.original H.ops.endpoint (L.presents _)
    (L.row.componentThrough G ht _) le_rfl z.tempered h⟩

end GeometricData

variable (L G P) (F : ∀ K, (L.table K).AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} G.degree)

/-- A common atlas with coherent ordered systems. The changes require
comparison of tests and GL traces, with no changed packet identity as input. -/
def LinkedTwists : Prop :=
  let B := L.table G.extension
  ∃ (D : B.Transfers.{u,v,w,i,g,max g (t+1) r,o,a}) (A : Atlas P.F.Carrier D)
    (e : L.transfer G.extension = A.table), ∀ ψ, ∀ c : G.CoTempered ψ,
      (∀ s (q : B.Choice D.transfer (G.key ψ) s), A.Covers q) ∧
      ∃ H : GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} L ψ c P,
        H.U = F G.extension ∧ H.LinkedSystems A e

theorem componentTwists_of_links (ht : L.row.ComponentTemperedInput G)
    (links : L.LinkedTwists.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P F) :
    L.ComponentTwists.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P F := by
  obtain ⟨D,A,e,all⟩ := links
  refine ⟨D,A,e,?_⟩
  intro φ hφ
  obtain ⟨hc,H,hu,h⟩ := all φ hφ
  exact ⟨hc,H,hu,H.orderedSystems_of_links A e ht h⟩

/-- All twists from the two original tempered identities in the weak range
and the indicated comparison data. -/
theorem component_orbital_of_links
    (pr : PrincipalReductionStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d,l})
    (geo : L.StageGeometry.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P F)
    (out : (F G.extension).AssignedOutside)
    (links : L.LinkedTwists.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P F)
    (ref : (L.row.transfer G.extension).ReferenceTests G.degree)
    (C : Comparisons W) (hh : (L.row.componentClaims C).Hypothesis511 G) :
    L.ComponentOrbital.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P F := by
  have ht := (L.row.componentHypothesis511_iff C G).mp hh
  exact L.component_orbital G P F pr geo out (L.componentTwists_of_links G P F ht links) ht ref

end LocalSystem
end Langlands.Endoscopy.Classification
