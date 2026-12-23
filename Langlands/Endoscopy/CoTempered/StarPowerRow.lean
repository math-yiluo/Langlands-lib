import Langlands.Endoscopy.CoTempered.StarMatchedRow

/-! # Assigned swaps on a table with packetwise power data -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates PacketTable.AubertFamily
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open scoped Classical
universe u g r i o w t v k a l s

variable {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {W : Type w} [DecidableEq W]

variable (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
    (starScope L G (A.domain (L.ops G.extension))))

local notation "B₀" => L.table G.extension

/-- The two swap comparisons depend only on the Jacquet table and its
labels. The table can be constructed using divisibility on individual packets. -/
structure StarPowerRow (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} B₀ G.degree)
    (Z : StarRowLabels c) where
  T : JacquetTable B₀ W
  labels : T.L = Z.M
  previous : T.Previous
  nobad : ∀ (x : TableOcc B₀) (y : Key G.extension) (j : ((B₀).packet y).Occ), y.G.Tempered y.ψ →
    x.code = ⟨((B₀).P y).group,((B₀).packet y).label j⟩ → ((B₀).P y).bad = 0
  co : c.pres.residual.G.CoTempered c.pres.residual.ψ
  D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,s} c.blocks T.L
  infinitesimal : D.I = U.R
  assigned : HEq D.row (U.source c.pres.residual ((residualBound c.pres).trans c.inRange.1.bound) co)
  dual : D.dual = U.J
  perm : Equiv.Perm (TableIrr B₀)
  action : JacquetHead.Action D.dual perm
  group : (B₀).Y.group D.occ.code.1 = c.X.D.inducing.group
  model : HEq (((B₀).Y.group D.occ.code.1).model (U.J.dual _ D.occ.code.2)) c.X.D.π₀
  ambient : (B₀).C.goodType ((B₀).P c.key).group (c.pres.gl c.T.j) →
    ∃ H : JacquetAmbient c T D, HEq H.row (U.source c.key c.inRange.1.bound c.inRange.1.2)

set_option maxHeartbeats 2000000 in
/-- Choose labels and match any table with those labels and the previous
power property, retaining the given operators. -/
def StarPowerRowStatement : Prop :=
  StarRowLemmas.{u,g,r,i,o,w,t,v,k,a,l,s} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)),
    L.TemperedInput G → StarTablePairings L G → StarSpectral.InRange (L.transfer G.extension) G.degree →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
      (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
      StarRowModels (L := L) (G := G) U A →
    ∀ {W : Type w} [DecidableEq W], Nonempty (W ≃ A.P.Label) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    ∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (R.ops G.extension) S W
        (starScope R G (F.domain (R.ops G.extension))), Function.Surjective c.blocks.basis →
      ∃ Z : StarRowLabels (L := R) (G := G) (A := F) c,
        ∀ T : JacquetTable (R.table G.extension) W, T.L = Z.M → T.Previous →
          ∃ H : StarPowerRow (L := R) (G := G) (A := F) c (StarBounded.family U) Z, H.T = T

end Langlands.Endoscopy.CoTempered
