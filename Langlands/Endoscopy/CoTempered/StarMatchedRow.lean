import Langlands.Endoscopy.CoTempered.StarBoundedFamily
import Langlands.Endoscopy.CoTempered.StarBaseLabels
import Langlands.Endoscopy.CoTempered.StarJacquetTable
import Langlands.Endoscopy.CoTempered.StarInitialBranch

/-! # Matching the Jacquet operators to the assigned packet rows -/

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

/-- Field data for the original assigned family. The inverse Aubert
permutation acts on the entire table of irreducible classes. -/
structure StarRowModels (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s}
    (L.table G.extension) G.degree) (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l}
    (L.table G.extension) S) where
  assigned : U.Assigned
  onto : ∀ H, Function.Surjective (U.J.dual H)
  bases : U.Bases
  labels : WeilLabels bases A.M
  full : Function.Surjective labels.names
  coordinates : PacketCoordinates (L.table G.extension)
  closed : ∀ b, ∃ d, A.M.Swapped b d
  component : ∀ σ : Equiv.Perm (L.table G.extension).C.Block, (∀ b, A.M.Swapped b (σ b)) →
    ∀ x h co, SwapComponent σ (U.source x h co).swap

variable (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
    (starScope L G (A.domain (L.ops G.extension))))

local notation "B₀" => L.table G.extension

/-- Block and segment labels chosen before fixing the Jacquet operators. -/
structure StarRowLabels where
  M : TableLabels B₀ W
  Z : InitialSegmentLabels c
  catalog : BlockTraceCatalog B₀
  coordinates : ∀ x : Key G.extension, Nonempty (StarCoordinates c.X.D.factors x.G c.T.base)
  tempered : ∀ x : Key G.extension, x.G.Tempered x.ψ →
    ∀ e : StarCoordinates c.X.D.factors x.G c.T.base, Nonempty (TemperedBlockLabels M c.blocks.basis x e)
  marked : Z.f c.mark.ρ = c.X.block
  ordinary : ∀ b, matrixConstituents (c.mark.ordinary.weil b) = {c.blocks.basis (Z.f b)}

/-- The inducing and ambient comparisons with the assigned family on the
same table of actual Jacquet multiplicities. -/
structure StarMatchedRow (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} B₀ G.degree)
    (Z : StarRowLabels c) {E : Type u} [Field E] [TopologicalSpace E]
    (Y : StarTableData B₀ E Z.M) where
  T : JacquetTable B₀ W
  labels : T.L = Z.M
  operators : T.jac = Y.jac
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

/-- The implications used for restriction, construction of the table and
comparison of the assigned swaps. -/
structure StarRowLemmas : Prop where
  family : StarBoundedFamilyStatement.{g,max g r,i,o,t,v,k,s}
  bases : StarBaseLabelsStatement.{u,g,max g r,i,o,t,v,k,s,w}
  spectral : StarSpectralStatement.{t,v,k,i,g,max g r,o,a}
  independence : LocalIndependenceStatement.{t,v,k,i,g,max g r,o}
  table : StarJacquetTableStatement.{t,v,k,i,g,max g r,o,a,w,u}
  swap : StarFieldSwapStatement.{u,g,r,i,o,w,t,v,k,a,l,s}
  comparisons : StarSwapLemmas.{u,g,max g r,i,o,w,t,v,k,a,l,s}

set_option maxHeartbeats 2000000 in
/-- Transport the assignment to the bounded system and choose compatible
labels there. Every realization of the Jacquet operators on those labels
then gives a matched row. -/
def StarMatchedRowStatement : Prop :=
  StarRowLemmas.{u,g,r,i,o,w,t,v,k,a,l,s} →
  JacquetCriterionStatement.{w,max o t,max ((max g r)+1) v,i,o,(max g r)+1} →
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
        ∀ {E : Type u} [Field E] [TopologicalSpace E] (Y : StarTableData (R.table G.extension) E Z.M),
          Nonempty (StarMatchedRow (L := R) (G := G) (A := F) c (StarBounded.family U) Z Y)

end Langlands.Endoscopy.CoTempered
