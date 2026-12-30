import Langlands.Endoscopy.Classification.LocalAubertReference

/-! # Ordered transfer for further choices on the installed packet table -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet PacketTable PacketTable.AubertFamily CoTempered
open scoped Classical PadicField.CanonicalLocalField
universe u v w i g r o a t l b m d
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.AubertFamily
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ}
    (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    {x : Key K} {s : A (B.P x).I}

/-- Adjoining the new packets changes neither the available ordered
choices nor their keys, twists, and induced embeddings. -/
def extendChoice (x : Key K) (s : A (B.P x).I) :
    B.Choice D.transfer x s ≃ U.extend.Choice (U.transfers D).transfer x s where
  toFun q := ⟨⟨q.pos.key, q.pos.factor, q.pos.eq⟩, ⟨q.neg.key, q.neg.factor, q.neg.eq⟩,
    q.xi, q.induced⟩
  invFun q := ⟨⟨q.pos.key, q.pos.factor, q.pos.eq⟩, ⟨q.neg.key, q.neg.factor, q.neg.eq⟩,
    q.xi, q.induced⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem extendChoice_self (x : Key K) (s : A (B.P x).I) :
    U.extendChoice D x s (D.choice x s) = (U.transfers D).choice x s := rfl

theorem principal_match_iff (x : Key K) (f : {f : (D.L x).Coset → ℂ // (D.L x).test f})
    (h : B.S.ConnectedTest (B.P x).group) :
    ((U.transfers D).L x).matching ((U.transfers D).L x).principal f h ↔
      (D.L x).matching (D.L x).principal f h := Iff.rfl

/-- This compares tests, without asserting equality of the packet values. -/
theorem ordered_match_iff (q : B.Choice D.transfer x s)
    (f : B.S.Test (B.P x).group) (h : (B.endoscopic q).Tests) :
    (U.extend.S.Support (U.extend.P x) s f ∧
      (U.extend.endoscopic (U.extendChoice D x s q)).Matches f h) ↔
    (B.S.Support (B.P x) s f ∧ (B.endoscopic q).Matches f h) := Iff.rfl

theorem temperedPointECR2_iff (hp : ∀ y, B.Presents y) (ht : x.G.Tempered x.ψ) :
    (U.transfers D).PointECR2 x ↔ D.PointECR2 x := by
  refine forall_congr' fun s => ?_
  rw [U.endoscopic_eq D hp ht s, U.extend_tempered ht]
  rfl

end PacketTable.AubertFamily

namespace LocalSystem

/-- Change transfers at one extension. The representations, packets, and
operators on their residual supports are unchanged. -/
private def atTransfer (L : LocalSystem.{u,v,w,i,g,r,o,a} W) {K : Option (Quadratic W)}
    (D : (L.table K).Transfers.{u,v,w,i,g,r,o,a}) : LocalSystem.{u,v,w,i,g,r,o,a} W where
  table := L.table
  presents := L.presents
  transfer := Function.update L.transfer K D
  ops J :=
    let O := L.ops J
    ⟨O.linear, O.model, O.lift, O.adm, O.normalized, O.extension⟩

namespace GeometricData
variable {L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W}
    {G : Index (Quadratic W)} {P : StarPlace.{t,u} W} {ψ : G.Param} {c : G.CoTempered ψ}
    (H : GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} L ψ c P)
    (D : (L.table G.extension).Transfers.{u,v,w,i,g,max g (t+1) r,o,a})

/-- Ordered cuts for the chosen twists with the original geometric models.
The only character input is at the exchanged tempered parameter. -/
def OrderedInput : Prop :=
  let z := (H.U.source (G.key ψ) le_rfl c).swap
  OrderedData D.row H.M H.ops.operators.models z ∧ D.PointECR2 z.original

/-- The original ordered data suffice at the distinguished choices. -/
theorem orderedInput_self (ht : L.row.TemperedInput G) :
    H.OrderedInput (L.transfer G.extension) := by
  let z := (H.U.source (G.key ψ) le_rfl c).swap
  have eq := (localIndex H.ops.endpoint).2.2.2 (L.transfer G.extension) z.original
  exact ⟨H.endoscopy, eq.2.1.mpr (ht G le_rfl z.φ z.tempered).1.2.2⟩

/-- Apply ordered descent without changing the packet assignment or
repeating the principal reduction or the overlap argument. -/
theorem ordered_for (ord : OrderedAubertStatement.{u,v,w,i,g,max g (t+1) r,o,a,l})
    (ha : H.U.Assigned) (input : H.OrderedInput D) :
    D.row.ECR2 (G.key ψ) ∧ D.PointECR2 (G.key ψ) ∧
    ∃ cl : Closed (n := G.degree) D (G.key ψ),
      H.U.PointEndoscopic D (G.key ψ) le_rfl c cl := by
  let x := G.key ψ
  let z := (H.U.source x le_rfl c).swap
  let L' := L.atTransfer D
  have he : L'.transfer G.extension = D := Function.update_self _ _ _
  have hr : L'.row.transfer G.extension = D.row := congrArg Transfers.row he
  have h := endoscopic_of_ordered (L := L'.row) (x := x) ord starCatalog swapLabels
    H.M H.coord H.U le_rfl c H.ops.operators.models H.signs.duality
  rw [hr] at h
  have ht := ((localIndex H.ops.endpoint).2.2.2 D z.original).2.1.mp input.2
  obtain ⟨cl,hv⟩ := h input.1 ht
  obtain ⟨hs,hj⟩ := H.signs.star_virtual
  have row := (H.U.endoscopic_iff_ecr2 (D := D.row) ha hs hj le_rfl c cl).mp hv
  exact ⟨row, ((localIndex H.ops.endpoint).2.2.2 D x).2.1.mpr row, cl,
    (H.U.pointEndoscopic_iff D x le_rfl c H.ops.endpoint hj cl).mpr hv⟩

/-- Products agree across two systems of ordered twists at a common
supported full test. No identification of the two tensor spaces is needed. -/
theorem ordered_agree (ord : OrderedAubertStatement.{u,v,w,i,g,max g (t+1) r,o,a,l})
    (ha : H.U.Assigned) (input : H.OrderedInput D)
    (D' : (L.table G.extension).Transfers.{u,v,w,i,g,max g (t+1) r,o,a})
    (input' : H.OrderedInput D') :
    let B := L.table G.extension
    let x := G.key ψ
    ∀ s f, B.S.Support (B.P x) s f → ∀ h h', (D.E x s).Matches f h →
      (D'.E x s).Matches f h' → B.pointProduct (D.E x s) h = B.pointProduct (D'.E x s) h' := by
  intro B x s f hf h h' hm hm'
  exact ((H.ordered_for D ord ha input).2.1 s f hf h hm).trans
    ((H.ordered_for D' ord ha input').2.1 s f hf h' hm').symm

end GeometricData

variable (L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W)
    (G : Index (Quadratic W)) (P : StarPlace.{t,u} W)
    (F : ∀ K, (L.table K).AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} G.degree)
    (R : ∀ K, ((F K).transfers (L.transfer K)).Operators)
    (C : Comparisons W)

/-- At any further system of choices the tempered identity can be
supplied on the starting table. The cuts use the installed geometry. -/
theorem orderedInput_of_start {ψ : G.Param} {c : G.CoTempered ψ}
    (H : GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} (L.extend F R) ψ c P)
    (D : (L.table G.extension).Transfers.{u,v,w,i,g,max g (t+1) r,o,a})
    (cuts : OrderedData ((F G.extension).transfers D).row H.M H.ops.operators.models
      (H.U.source (G.key ψ) le_rfl c).swap)
    (ht : D.PointECR2 (H.U.source (G.key ψ) le_rfl c).swap.original) :
    H.OrderedInput ((F G.extension).transfers D) :=
  ⟨cuts, ((F G.extension).temperedPointECR2_iff D (L.presents _)
    (x := (H.U.source (G.key ψ) le_rfl c).swap.original)
    (H.U.source (G.key ψ) le_rfl c).swap.tempered).mpr ht⟩

variable
    (pr : PrincipalReductionStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d,l})
    (ord : OrderedAubertStatement.{u,v,w,i,g,max g (t+1) r,o,a,l})
    (geo : (L.extend F R).StageGeometry.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P
      (fun K => (F K).installed))
    (tests : (L.row.transfer G.extension).ReferenceTests G.degree)

include pr ord geo tests

/-- Extract the fixed geometry with its assigned packets and the actual
endpoint from the same inputs as `construct_of_reference`. In particular,
`ordered_for` can then be used with further systems of choices. -/
theorem assigned_geometry (hh : (L.row.claims C).Hypothesis511 G)
    (ψ : G.Param) (c : G.CoTempered ψ) :
    ∃ H : GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} (L.extend F R) ψ c P,
      H.U = (F G.extension).installed ∧ H.U.Assigned ∧
      ((L.extend F R).table G.extension).TrivialEndpoint ∧
      H.OrderedInput ((L.extend F R).transfer G.extension) := by
  have ht := (L.extend_tempered F R G).mpr ((L.row.boundary C G).2.1.mp hh)
  have ha : (F G.extension).installed.Assigned := by
    apply (F G.extension).assigned_iff.mpr
    apply (F G.extension).overlap_of_installed
    apply (L.extend F R).reference_compatibility G P (fun K => (F K).installed) pr ord geo ht
    change (((F G.extension).transfers (L.transfer G.extension)).row).ReferenceTests G.degree
    rw [transfers_row]
    exact (F G.extension).reference_extension _ tests
  obtain ⟨H, same⟩ := StageGeometry.target (L.extend F R) G P (fun K => (F K).installed) geo
  exact ⟨H ψ c, same ψ c, (same ψ c).symm ▸ ha, (H ψ c).ops.endpoint,
    (H ψ c).orderedInput_self ht⟩

end LocalSystem
end Langlands.Endoscopy.Classification
