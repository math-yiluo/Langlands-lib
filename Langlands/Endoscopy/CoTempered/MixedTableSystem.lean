import Langlands.Endoscopy.CoTempered.MixedComponentSelectionTable
import Langlands.Endoscopy.CoTempered.StarJacquetAction
import Langlands.Endoscopy.CoTempered.StarJacquetTable
import Langlands.Endoscopy.Classification.ComponentSystem

/-! # The bounded table for mixed selection with component temperedness -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet MixedTableScope MixedEndpoint
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open scoped Classical
universe u g r i o w t v k a f s

set_option maxHeartbeats 2000000 in
/-- The common family, separation and support data for selection. The second
conclusion tracks the groups of a positive column and its second derivative
at the coincident endpoint. -/
def MixedTableSystemStatement : Prop :=
  MixedTableScopeStatement.{u,g,r,i,o,w,t,v,k,f} → TableSeparationStatement.{u,g,r,i,o,w,t,v,k} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (K : Option (Quadratic V)),
    L.ComponentTemperedInput G → StarTablePairings L G →
    (∀ x : Key K, ((L.table K).group x).AbelianIndexTwo → x.G.degree ≤ 2) →
    let B := (StarBounded.cut G.degree L).table K
    ∀ {W : Type w} [DecidableEq W] {E : Type f} [Field E] [TopologicalSpace E]
      (T : JacquetTable B W) (H : TableJacquetData B E W), H.Actual T.jac → H.Tower →
    ∀ {F : StarFactors.{u}} {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
      (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)), BlockTraceCatalog B →
    (∀ x : Key K, x.G.Tempered x.ψ → ∃ e : StarCoordinates F x.G base,
      Nonempty (TemperedBlockLabels T.L basis x e)) →
    (∀ ξ, TableJacquetData.AbsentTransfer.{t,v,k,i,g,r,o,w,s} T.L ξ T.jac) →
    (∀ G' : Index (Quadratic V), ∃ A : MixedTail.Scope T.spectrum,
      MixedComponentSelectionTable.System.{g,r,i,o,w,t,v,k,f,s} T H A G') ∧
    ∀ (b : W) (d : ℕ) (M : B.C.G) (y : TableIrr B), 2 ≤ d → 0 < H.rank b →
      0 < (B.index M).degree → (B.index M).SameFamily (B.index y.1) →
      (B.index y.1).degree = (B.index M).degree + 2 * d * H.rank b →
      ∀ z, y = z ∨ (T.jac b d ^ 2) (atom y) z ≠ 0 → z.1 = M ∨ 2 < (B.index z.1).degree

#check MixedTableSystemStatement
end Langlands.Endoscopy.CoTempered
