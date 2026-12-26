import Langlands.Endoscopy.CoTempered.MixedHeadSelection
import Langlands.Endoscopy.CoTempered.MixedHeadTempered
import Langlands.Endoscopy.CoTempered.MixedComponentScalarFamily
import Langlands.Endoscopy.CoTempered.MixedPlaneComponentStep
import Langlands.Endoscopy.CoTempered.MixedInducedSum

/-! # From the mixed standard comparisons to the two inner families -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet ECR MixedReplacement MixedEndpoint MixedPlane
open MixedTableScope MixedComponentSelectionTable MixedRealization
open scoped Classical
universe u g r i o w t v k a l h f s m
set_option maxHeartbeats 3600000
namespace MixedHead
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {W : Type w} [DecidableEq W]
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {names : MixedKeys.Names c}
    {P : MixedKeys.Pair c names (MixedShift.replacement c.X C id rfl rfl)}
    {e x z : Key K} {p : (L.table K).Presentation e}
    {T : JacquetTable (L.table K) W} {I : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    {A : MixedTail.Scope T.spectrum} {N : P.p.Counts} {H : P.q.Counts}

local notation "B₀" => L.table K

section
variable {U : Rows P.q p x z (MixedShift.replacement c.X C id rfl rfl).blocks names.block}
    (D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I) (Ω : MixedTail.Scope T.spectrum)

/-- Keep the full table result for the subsequent ambient Jacquet calculation.
The two comparisons and the parameters refer to the same diagonal keys. -/
structure Prepared where
  choices : Choices D
  result : Result Ω choices.diagrams
  params : Parameters (L.ops K) P.q p.residual (MixedShift.replacement c.X C id rfl rfl).blocks D.base.same
  groupD : p.residual.G = P.q.residual.G
  groupE : e.G = P.y.G
  diagD : p.residual.G.Tempered p.residual.ψ
  diagE : e.G.Tempered e.ψ
  marked : ∀ h : (B₀).Presentation z, U.Aligned h →
    ∀ (good : {j // (B₀).C.goodType ((B₀).P z).group (h.gl j)})
      (new : {j // (B₀).C.goodType ((B₀).P P.y).group (P.q.gl j)}),
    choices.A.erase (Packet.e (P.q.places (.inr (new,false)))) = Packet.e (h.places (.inr (good,false)))
end

/-- For an ordinary inner presentation the splitting and reordering give
the simultaneous quotient map of standard modules. -/
def Prepared.ordinary {b : (B₀).Presentation z} {U : Rows P.q p b.residual z (MixedShift.replacement c.X C id rfl rfl).blocks names.block}
    {D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I} (Y : Prepared D A)
    (J : MixedAubert.Comparison P.p N P.q H) {Z : b.Counts} (inner : (L.ops K).Realizes b Z)
    (order : ∀ j, Reordering (L.ops K) P.q (D.F.standard j)
      ((L.ops K).ind b (((B₀).packet b.residual).toSupport j)) (Z.label (((B₀).packet b.residual).label j))
      (fun k => D.V.standard (Z.matchOcc ⟨j,k⟩))) :
    MixedComponentScalar.FamilyRow.{u,g,r,i,o,w,t,v,k,a,l,h} P N H b Z :=
  ⟨J,p.residual,e,Y.groupD,Y.groupE,Y.diagD,Y.diagE,Y.result.input,D.V,Y.choices.A,
    ⟨Y.params.base,Y.params.ext,Y.params.detects₀,Y.params.detects,Y.params.diagonal,Y.params.tempered,
      surjection_of_reordering (F := D.F) (V := D.V) inner order⟩,Y.result.outside D.swap.occ⟩

/-- The split-plane case uses the binary induction at the specified weight.
No presentation is needed for the induction from degree zero to the plane. -/
def Prepared.plane {j : Fin P.q.t} {b : InnerKeys P.q j} {U : Rows P.q p b.base b.z (MixedShift.replacement c.X C id rfl rfl).blocks names.block}
    {D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I} (Y : Prepared D A)
    (J : MixedAubert.Comparison P.p N P.q H) (weight : b.Weight)
    (order : ∀ i, Reordering (L.ops K) P.q (D.F.standard i) (((B₀).group b.z).binaryInduced weight.χ)
      ((B₀).packet b.z).label D.V.standard) :
    ComponentRow.{u,g,max g r,i,o,w,t,v,k,a,l,h} P b N H :=
  ⟨J,p.residual,e,Y.groupD,Y.groupE,Y.diagD,Y.diagE,Y.result.input,D.V,Y.choices.A,
    Y.params.base,Y.params.ext,fun π => (Y.params.detects₀ π).mpr,fun π => (Y.params.detects π).mp,
    Y.params.diagonal,Y.params.tempered,weight,order⟩
end MixedHead
open MixedHead

/-- Prepare both comparisons and the Jacquet and tempered inputs under
the smaller-degree packet hypotheses, independently of the inner splitting. -/
def MixedHeadFamilyStatement : Prop :=
  MixedHeadTemperedStatement.{t,v,k,i,g,max g r,o,a,w} →
  MixedHeadSelectionStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f,s,m} →
  MixedHeadInductionStatement.{t,v,k,i,g,max g r,o,a,w,m} →
  MixedHeadDescentStatement.{t,v,k,i,g,max g r,o,a,w,m} →
  MixedHeadTransferStatement.{t,v,k,i,g,max g r,o,a} → MixedKernelStatement.{g,max g r,max g r} →
  MixedComponentSelectionTableStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f,s} →
  MixedBoundedStatement.{t,v,k,i,g,max g r,o,w,f,s} → MixedProjectionStatement.{t,v,k,i,g,max g r,o,w,f} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {W : Type w} [DecidableEq W]
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {names : MixedKeys.Names c}
    {P : MixedKeys.Pair c names (MixedShift.replacement c.X C id rfl rfl)}
    {e x z : Key K} {p : (L.table K).Presentation e}
    {U : Rows P.q p x z (MixedShift.replacement c.X C id rfl rfl).blocks names.block}
    {T : JacquetTable (L.table K) W} {I : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    {E : Type f} [Field E] [TopologicalSpace E] (H : TableJacquetData (L.table K) E W)
    (A : MixedTail.Scope T.spectrum) (D : SelectionData.{u,g,max g r,i,o,w,t,v,k,a,l,h,m} P U T I),
    C.CaseC → StandardRange (L.table K) → BinaryTempered V → L.PacketInput c.key.G →
    L.ComponentTemperedInput c.key.G → RankChange P.q.residual.G x.G → RankChange P.y.G z.G →
    e.G.Tempered e.ψ → Series (L.ops K) P.q p.residual (MixedShift.replacement c.X C id rfl rfl).blocks →
    MixedComponentSelectionTable.System.{g,max g r,i,o,w,t,v,k,f,s} T H A c.pres.residual.G →
    MixedSelectionTable.Segment T H A C D.swap.occ I → Nonempty (Prepared D A)

#check MixedHeadFamilyStatement
end Langlands.Endoscopy.CoTempered
