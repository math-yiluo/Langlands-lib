import Langlands.Endoscopy.CoTempered.MixedKeyChange
import Langlands.Endoscopy.CoTempered.MixedTemperedSignReduction

/-! # The tempered terminal sign on the two GL rows of an Aubert swap -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Parameter Parameter.LocalKind CoTempered TwistedAubert
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u v w i g r o a b d t
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
  {x : Key K} (s : B.Swap x) {p : ℕ} [Fact p.Prime]

namespace GLTransport
variable {E : PadicField.{b} p} {H : E.TopologicalData}
  (Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D s.original x H)

/-- Read the transport on the specified swap, keeping the actual charts,
operator and supporting shape. -/
def forSwap : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H :=
  ⟨Y.X,Y.shape,Y.supported,Y.source,Y.target,Y.oldTwist,Y.newTwist,Y.input,Y.operator⟩

theorem forSwap_transport : (Y.forSwap s).transport = Y := rfl

theorem forSwap_detects (β : ℂ) : (Y.forSwap s).Detects β ↔ Y.Detects β := Iff.rfl

end GLTransport

namespace Swap
variable {F : PadicField.{b} p} {E : Extension F}
  (R : MixedOperators.RowContext.{b,t,d} F E)
  {k : ℕ} {m : Fin k → ℕ}
  {A : ∀ j, ARep nonarchimedean (weilSubgroup F E) (m j)}
  {src : R.Row A} {tgt : R.Row (fun j => swapRep (A j))}
  (I : MixedOperators.Row R.σ R.square src.rep src.action (D.gl s.original))
  (J : MixedOperators.Row R.σ R.square tgt.rep tgt.action (D.gl x))

set_option maxHeartbeats 1500000 in
/-- A common parity tempered family, in the two normalized GL rows, gives
a detector on the original table with the chart change of those rows. -/
theorem comparison_of_rows (weyl : ColumnWeylStatement.{b,d,b})
    {δ : ℂ} (hp : ∀ j, R.Parity (A j) δ) (ht : ∀ j, TemperedA (A j))
    (hm : ∀ j, 0 < m j) (hn : ∑ j, m j = x.G.degree) :
    ∃ Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s (fieldData F E),
      Y.transport.changeGL = MixedComparisonKeys.rowChange I J ∧
      Y.Detects (MixedCross.sign R.lift A) := by
  have hs := R.temperedComparison_of_columnWeyl weyl A hp ht hm src tgt
  obtain ⟨C,hC,hβ⟩ := MixedFactorSign.detects R.continuous hn src.rep src.finite
    src.action src.twists I J hs
  let T := MixedFactorSign.transport R.continuous hn src.rep src.finite src.action
    src.twists C hC I J
  refine ⟨T.forSwap s, ?_, (T.forSwap_detects s _).mpr hβ⟩
  exact MixedComparisonKeys.transport_changeGL R.continuous hn src.rep src.finite
    src.action src.twists C hC I J

end Swap
end Langlands.Endoscopy.Classification.PacketTable
