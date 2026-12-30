import Langlands.Endoscopy.CoTempered.StarSegmentRows
import Langlands.Endoscopy.CoTempered.TableDetects

/-! # The four induction rows from one attached cuspidal class -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear AubertLevi
open StarHeadPair StarLinearSegment PadicField.TopologicalData
universe t v k i g r o w u

/-- One and the same attached class supplies both endpoint twists. The two
singly shortened rows use the same residual test for the interior. -/
def StarSegmentPairStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K}
    {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} (T : F.TopologicalData),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B F.Carrier W) (ρ : W) (d : ℕ) (hd : 2 ≤ d)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n F.Carrier) → Prop)
      (rank : D.AttachedRank attached) (c : F.Carrier ≃+* F.Carrier)
      (hc : Continuous c) (hc' : Continuous c.symm),
    let a := dualAction (D.rank ρ) c hc hc'
    D.SegAttached T.toLocalFieldData attached →
    (∀ X, attached ρ (D.rank ρ) X → attached ρ (D.rank ρ) (SmoothRep.pullback a X)) →
    D.SupportGeometry ρ a →
    (∀ l, 0 < l → d-2 ≤ l → l ≤ d →
      StarSegmentRows.Positions.{t,v,k,i,g,max u r,o,w,u} T D ρ l a) →
    ∃ (A : SupercuspidalRep.{u,max g u r} (F := F.Carrier) (n := D.rank ρ))
      (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * d) F.Carrier))
      (X Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (d-1)) F.Carrier))
      (J : Option (SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (d-2)) F.Carrier))),
    let rows := TableJacquetData.HeadRows.{t,v,k,i,g,max u r,o,w,u} T D ρ
    let induce := fun {n} => @bySegment.{t,v,k,i,g,max u r,o,w,u} _ _ _ _ B _ _ _ W D n
    let inside := J.elim (unchanged B) induce
    attached ρ (D.rank ρ) A.obj ∧
    Cuts (line T (rank.pos ρ) A) d hd a (D.seg ρ d) (D.seg ρ (d-2)) S X Y J ∧
    rows d d d S (induce X) (induce Y) ∧
    rows (d-1) (d-2) d X (unused B) inside ∧
    rows (d-1) d (d-2) Y inside (unused B) ∧
    J.elim (d = 2) (fun Q => d ≠ 2 ∧ rows (d-2) (d-2) (d-2) Q (unused B) (unused B))

end Langlands.Endoscopy.CoTempered
