import Langlands.Endoscopy.Classification.LocalAubertMatching

/-! Varying ordered twists simultaneously at the two exchanged parameters. -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet PacketTable PacketTable.AubertFamily PacketTable.Orbital CoTempered
open scoped Classical PadicField.CanonicalLocalField
universe u v w i g r o a t l b m d

variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    (D : B.Transfers.{u,v,w,i,g,r,o,a})

namespace Transfers

/-- Vary the choices coherently on the whole table without changing any
matching predicate or any packet. -/
def vary (j : ∀ y t, B.Choice D.transfer y t) : B.Transfers.{u,v,w,i,g,r,o,a} :=
  { D with choice := j }

/-- Only the changed representatives need further character identities. -/
def Changes (j : ∀ y t, B.Choice D.transfer y t) (z : Key K) : Prop :=
  ∀ t, j z t ≠ D.choice z t → ∀ f, B.S.Support (B.P z) t f →
    ∀ h, (B.endoscopic (j z t)).Matches f h →
      B.pointProduct (B.endoscopic (j z t)) h = B.pointDistribution (B.P z) (B.packet z) t f

theorem point_of_changes (j : ∀ y t, B.Choice D.transfer y t) (z : Key K)
    (ht : D.PointECR2 z) (extra : D.Changes j z) : (D.vary j).PointECR2 z := by
  intro t
  by_cases he : j z t = D.choice z t
  · have eq : (D.vary j).E z t = D.E z t := congrArg (fun q => B.endoscopic q) he
    rw [eq]
    exact ht t
  · exact extra t he

/-- The comparison at a representative depends only on its own choice.
The coherent system witnessing that choice can depend on the representative. -/
theorem point_of_systems (x : Key K)
    (systems : ∀ s (q : B.Choice D.transfer x s),
      ∃ j, j x s = q ∧ (D.vary j).PointECR2 x)
    (j : ∀ y t, B.Choice D.transfer y t) : (D.vary j).PointECR2 x := by
  intro s
  obtain ⟨k,hk,h⟩ := systems s (j x s)
  have eq : (D.vary j).E x s = (D.vary k).E x s := congrArg (fun q => B.endoscopic q) hk.symm
  rw [eq]
  exact h s

end Transfers

theorem AubertFamily.selected_rows {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)
    (x : Key K) (ep : U.extend.TrivialEndpoint) (base : (U.transfers D).PointECR2 x)
    (extra : ∀ s (q : B.Choice D.transfer x s), q ≠ D.choice x s →
      ∃ j, j x s = q ∧ (U.transfers (D.vary j)).PointECR2 x) :
    ∀ s (q : U.extend.Choice (U.transfers D).transfer x s),
      (select (U.transfers D) q).row.ECR2 x := by
  have cover : ∀ s (q : U.extend.Choice (U.transfers D).transfer x s),
      ∃ j, j x s = q ∧ ((U.transfers D).vary j).PointECR2 x := by
    intro s q
    obtain ⟨q₀,rfl⟩ := (U.extendChoice D x s).surjective q
    by_cases he : q₀ = D.choice x s
    · subst q₀
      exact ⟨(U.transfers D).choice, rfl, base⟩
    obtain ⟨j,hj,h⟩ := extra s q₀ he
    exact ⟨fun y t => U.extendChoice D y t (j y t), congrArg (U.extendChoice D x s) hj, h⟩
  intro s q
  apply ((localIndex ep).2.2.2 (select (U.transfers D) q) x).2.1.mp
  exact (U.transfers D).point_of_systems x cover (select (U.transfers D) q).choice

end PacketTable

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W)
    (G : Index (Quadratic W)) (P : StarPlace.{t,u} W)
    (F : ∀ K, (L.table K).AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} G.degree)
    (R : ∀ K, ((F K).transfers (L.transfer K)).Operators)
    (C : Comparisons W)

private local instance : CharZero P.F.Carrier :=
  Algebra.charZero_of_charZero (Padic P.p) P.F.Carrier

/-- Every further ordered choice must extend to a system using common
Weil choices and geometric cuts. Additional character input is confined to
changed entries at the exchanged tempered key of the starting table. -/
def TwistInputs : Prop :=
  let D := L.transfer G.extension
  let U := F G.extension
  ∀ (ψ : G.Param) (c : G.CoTempered ψ),
    ∃ H : GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} (L.extend F R) ψ c P,
      H.U = U.installed ∧
      let x := G.key ψ
      let z := (H.U.source x le_rfl c).swap
      ∀ s (q : (L.table G.extension).Choice D.transfer x s), q ≠ D.choice x s →
        ∃ j, j x s = q ∧
          OrderedData (U.transfers (D.vary j)).row H.M H.ops.operators.models z ∧
          D.Changes j z.original

/-- One atlas for all twists on the extended table. -/
def TwistCharts : Prop :=
  let E := L.extend F R
  let B := E.table G.extension
  ∃ (T : B.Transfers.{u,v,w,i,g,max g (t+1) r,o,a}) (A : Atlas P.F.Carrier T),
    E.transfer G.extension = A.table ∧
    ∀ ψ, G.CoTempered ψ → ∀ s (q : B.Choice T.transfer (G.key ψ) s), A.Covers q

/-- The fixed assignment, both normalized identities and coverage of
all ordered choices represented in this table. -/
def OrbitalCharacters : Prop :=
  let E := L.extend F R
  let B := E.table G.extension
  let V := E.transfer G.extension
  L.ConstructedCharacters G F R ∧ ∀ ψ, G.CoTempered ψ →
    B.TrivialEndpoint ∧ ConnectedConversion B ∧
    ∀ s (q : B.Choice V.transfer (G.key ψ) s), ∃ J : Charts P.F.Carrier V q, J.OnTable

variable
    (pr : PrincipalReductionStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d,l})
    (geo : (L.extend F R).StageGeometry.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P
      (fun K => (F K).installed))
    (tests : (L.row.transfer G.extension).ReferenceTests G.degree)
    (inputs : TwistInputs.{u,v,w,i,g,r,o,a,t,l,b,m,d} L G P F R)
    (charts : TwistCharts.{u,v,w,i,g,r,o,a,t,l} L G P F R)

include pr geo tests inputs charts

theorem construct_all_twists (hh : (L.row.claims C).Hypothesis511 G) :
    OrbitalCharacters.{u,v,w,i,g,r,o,a,t,l} L G P F R := by
  have h := L.construct_of_reference G P F pr orderedAubert R geo tests C hh
  refine ⟨h, ?_⟩
  intro ψ c
  obtain ⟨T,A,e,hc⟩ := charts
  obtain ⟨H₀,hs,ha,ep,_⟩ := L.assigned_geometry G P F R C pr orderedAubert geo tests hh ψ c
  obtain ⟨H,hu,extra⟩ := inputs ψ c
  have assigned : H.U.Assigned := by rw [hu, ← hs]; exact ha
  let x := G.key ψ
  let U := F G.extension
  let D := L.transfer G.extension
  let z := (H.U.source x le_rfl c).swap
  have ht := (L.extend_tempered F R G).mpr ((L.row.boundary C G).2.1.mp hh)
  have old : D.PointECR2 z.original :=
    (U.temperedPointECR2_iff D (L.presents _) z.tempered).mp (H.orderedInput_self ht).2
  have rows := U.selected_rows D x ep (h ψ c).2.2.1.2.2 (by
    intro s q hq
    obtain ⟨j,hj,cuts,changes⟩ := extra s q hq
    have orig := D.point_of_changes j z.original old changes
    have data := L.orderedInput_of_start G P F R H (D.vary j) cuts orig
    exact ⟨j,hj,(H.ordered_for _ orderedAubert assigned data).2.1⟩)
  exact ⟨ep, connectedConversion _, fun s =>
    A.prescribed e ep (hc ψ c s) (h ψ c).2.1.2.1 (rows s)⟩

theorem construct_all_twists_early (hb : (L.row.claims C).Below G) (he : L.row.Early C G) :
    OrbitalCharacters.{u,v,w,i,g,r,o,a,t,l} L G P F R :=
  L.construct_all_twists G P F R C pr geo tests inputs charts ((L.row.boundary C G).2.2 hb he).2.2.1

theorem construct_all_twists1104 (h0 : ∀ K, (L.table K).TrivialEndpoint)
    (hh : (L.row.claims C).Hypothesis1104 G) (supp : L.Supplement G) :
    OrbitalCharacters.{u,v,w,i,g,r,o,a,t,l} L G P F R := by
  have ranges := L.pointRanges h0 G
  have hp := (ranges.2.2.2 C).1.mp hh
  exact L.construct_all_twists G P F R C pr geo tests inputs charts
    ((ranges.2.2.2 C).2.1.mpr ((ranges.2.2.1 hp).mpr supp))

end LocalSystem
end Langlands.Endoscopy.Classification
