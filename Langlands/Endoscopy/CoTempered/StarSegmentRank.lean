import Langlands.Endoscopy.CoTempered.StarSegmentRows
import Langlands.Endoscopy.CoTempered.StarJacquetAction

/-! # Induction at the cuspidal rank from the singleton positions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification GeneralLinear StarTableQuotient TableJacquetData
universe t v k i g r o w u

/-- The extension in the singleton row finds every parabolic of the
cuspidal rank. In particular it controls the inductions of all twists. -/
def StarSegmentRankStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {W : Type w}
    {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} (T : F.TopologicalData),
    letI := T.topology
    ∀ (D : TableJacquetData B F.Carrier W) (ρ : W)
      (a : GeneralLinear (D.rank ρ) F.Carrier ≃ₜ* GeneralLinear (D.rank ρ) F.Carrier)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n F.Carrier) → Prop),
    D.Tower → D.SegAttached T.toLocalFieldData attached →
    StarSegmentRows.Positions.{t,v,k,i,g,r,o,w,u} T D ρ 1 a →
    (∀ d, FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D ρ d) ∧
    ((∀ H H' L, D.levi H (D.rank ρ) H' = some L → ∀ τ : B.S.Irr H,
        (jacquet L ((B.Y.group H).model τ)).IsAdmissible) →
      (∀ H', ∃ H L, D.levi H (D.rank ρ) H' = some L ∧ ∃ b, D.SupportPositions ρ L a b) →
      D.SupportGeometry ρ a)

end Langlands.Endoscopy.CoTempered
