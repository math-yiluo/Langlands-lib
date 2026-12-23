import Langlands.Endoscopy.CoTempered.StarPowerRow
import Langlands.Endoscopy.CoTempered.InitialParity
import Langlands.Endoscopy.Classification.TensorCatalog

/-! # Tempered support of the marked standard module -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter PacketCoordinates
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l s
set_option maxHeartbeats 3000000

/-- The chosen ordinary residual parameter has no bad blocks. Its diagonal
weights occur, with multiplicities, in the original tempered packet. -/
def StarOrdinaryGoodStatement : Prop :=
  InitialSupportStatement.{u,g,max g r,i,o,t,v,k,l} →
  InitialParityStatement.{u,g,max g r,i,o,t,v,k} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    {Z : StarRowLabels c} (M : StarPowerRow c U Z),
    (L.table G.extension).TensorCatalog A.M.rep → PacketCoordinates (L.table G.extension) →
    (∀ b, (L.table G.extension).C.arthurDim b = 1 → ∃ d, A.M.Swapped b d) →
    StarCuspidalTrace U.J A.P S A.E.segment →
    ((L.table G.extension).P c.mark.ordinary.key).bad = 0 ∧
    InitialSupport.weights A.M c.mark.ordinary.key ≤ InitialSupport.weights A.M M.D.occ.key

end Langlands.Endoscopy.CoTempered
