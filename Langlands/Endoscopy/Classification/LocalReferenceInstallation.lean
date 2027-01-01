import Langlands.Endoscopy.Classification.AubertMeasuredRows
import Langlands.Endoscopy.Classification.LocalReferenceProducts

/-! # Measured atlas and product tests under co-tempered packet installation -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.AubertFamily
open Packet Orbital HarmonicAnalysis
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u v w i g r o a l t b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ}
    (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K} {s : A (B.P x).I}
    {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]

/-- Use the same two lookup functions, including their missing entries. -/
def extendAtlas (Q : Atlas F D) : Atlas F (U.transfers D) where
  principal j := Q.principal ⟨j.key,j.embedding⟩
  ordered j := Q.ordered ⟨j.G,j.H,j.J,j.embedding⟩

private def fromRelations (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (pr : ∀ y, (D.gl y).Embedding → SchwartzBruhat (D.gl y).glGroup.X →
      B.S.ConnectedTest (B.P y).group → Prop)
    (ord : ∀ G H J, D.transfer.Embedding G H J → B.S.Test G →
      (B.S.Point H × B.S.Point J → ℂ) → Prop) : U.extend.Transfers.{u,v,w,i,g,r,o,a} where
  gl y := { (U.transfers D).gl y with matching := pr y }
  transfer := { D.transfer with matching := ord }
  choice y t :=
    let q := (U.transfers D).choice y t
    ⟨q.pos,q.neg,q.xi,q.induced⟩

theorem extendAtlas_table (Q : Atlas F D) :
    (U.extendAtlas Q).table = U.transfers Q.table := by
  refine congrArg₂ (U.fromRelations D)
    (x := fun y e => (U.extendAtlas Q).glRelation ⟨y,e⟩)
    (x' := fun y e => Q.glRelation ⟨y,e⟩)
    (y := fun G H J e => (U.extendAtlas Q).ordRelation ⟨G,H,J,e⟩)
    (y' := fun G H J e => Q.ordRelation ⟨G,H,J,e⟩) ?_ ?_
  · funext y e
    unfold Atlas.glRelation extendAtlas
    cases Q.principal ⟨y,e⟩ <;> rfl
  · funext G H J e
    unfold Atlas.ordRelation extendAtlas
    cases Q.ordered ⟨G,H,J,e⟩ <;> rfl

theorem extendAtlas_at {V : B.Transfers.{u,v,w,i,g,r,o,a}}
    (Q : Atlas F D) (ha : V = Q.table) :
    U.transfers V = (U.extendAtlas Q).table :=
  (congrArg U.transfers ha).trans (U.extendAtlas_table Q).symm

/-- All cut groups, Weyl indices and measured orbit rows are unchanged. -/
def extendCuts {Q : Atlas F D} (Y : Q.table.row.OrderedCuts x s) :
    (U.extendAtlas Q).table.row.OrderedCuts x s where
  P := Y.P
  Q := Y.Q
  R := Y.R
  fp := Y.fp
  fq := Y.fq
  fr := Y.fr
  ambient := Y.ambient
  pos := Y.pos
  neg := Y.neg
  rows := Y.rows
  ambientRank := Y.ambientRank
  endoscopicRank := Y.endoscopicRank
  groupOrbits := Y.groupOrbits
  leviOrbits := Y.leviOrbits

def extendMeasured {Q : Atlas F D} {Y : Q.table.row.OrderedCuts x s}
    (M : Q.MeasuredRows Y) :
    (U.extendAtlas Q).MeasuredRows (U.extendCuts Y) :=
  ⟨M.entry,M.lookup,M.central,M.tori,M.classes,M.source,M.diagonal,M.mixed⟩

theorem extendMeasured_data {Q : Atlas F D} {Y : Q.table.row.OrderedCuts x s}
    (M : Q.MeasuredRows Y) :
    (U.extendMeasured M).entry = M.entry ∧
    (U.extendMeasured M).classes = M.classes ∧
    (U.extendMeasured M).classes.scale = M.classes.scale :=
  ⟨rfl,rfl,rfl⟩

/-- The reference chart only uses the selected matching predicates and
groups. Its readings are independent of the packet occurrences. -/
def extendReference (C : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D x s) :
    Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} (U.transfers D) x s where
  O := C.O
  realizes := C.realizes
  ambient := C.ambient
  point := C.point
  source := C.source
  pos := ⟨C.pos.A,C.pos.source,C.pos.target,C.pos.realizes,C.pos.read,C.pos.orbital⟩
  neg := ⟨C.neg.A,C.neg.source,C.neg.target,C.neg.realizes,C.neg.read,C.neg.orbital⟩

theorem extendReference_products (C : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D x s) :
    (U.extendReference C).ProductTests ↔ C.ProductTests := Iff.rfl

theorem extendProducts
    (charts : ∀ s, ∃ C : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D x s, C.ProductTests) :
    ∀ s, ∃ C : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} (U.transfers D) x s,
      C.ProductTests := by
  intro s
  obtain ⟨C,p⟩ := charts s
  exact ⟨U.extendReference C,(U.extendReference_products C).mpr p⟩

theorem extendAtlas_products {Q : Atlas F D}
    (charts : ∀ s, ∃ C : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} Q.table.row x s,
      C.ProductTests) :
    ∀ s, ∃ C : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} (U.extendAtlas Q).table.row x s,
      C.ProductTests := by
  rw [U.extendAtlas_table Q, U.transfers_row]
  exact U.extendProducts charts

end Langlands.Endoscopy.Classification.PacketTable.AubertFamily
