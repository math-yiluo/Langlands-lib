import Langlands.Endoscopy.CoTempered.StarSupportGrades
import Langlands.Endoscopy.CoTempered.StarSegmentDerivative

/-! # The cuspidal derivative from the support geometry of the table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear AubertLevi
open StarTableQuotient
universe t v k i g r o w u

/-- Parabolic conditions at the inducing rank and the orbit positions for
one extension of each residual group. -/
structure TableJacquetData.SupportGeometry {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
    {E : Type u} [Field E] [TopologicalSpace E] {W : Type w}
    (D : TableJacquetData B E W) (ρ : W)
    (a : GeneralLinear (D.rank ρ) E ≃ₜ* GeneralLinear (D.rank ρ) E) : Prop where
  topology : ∀ H H' L, D.levi H (D.rank ρ) H' = some L → L.InductionTopology
  radical : ∀ H H' L, D.levi H (D.rank ρ) H' = some L →
    Jacquet.Localization.IsLimitOfCompactSubgroups L.U
  admissible : ∀ H H' L, D.levi H (D.rank ρ) H' = some L → ∀ τ : B.S.Irr H,
    (jacquet L ((B.Y.group H).model τ)).IsAdmissible
  positions : ∀ H', ∃ H L, D.levi H (D.rank ρ) H' = some L ∧
    SigmaCompactSpace (B.Y.group H).X ∧ ∃ b, D.SupportPositions ρ L a b

/-- For a positive segment exponent the actual Jacquet operator and
induction multiplicities satisfy the cuspidal derivative laws. -/
def StarSupportDerivativeStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
      (c : E ≃+* E) (hc : Continuous c) (hc' : Continuous c.symm)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E) → Prop),
      D.SegAttached T attached → 0 < D.rank ρ → 2 ≤ d → D.Tower →
      TableJacquetData.FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D ρ d →
      D.SupportGeometry ρ (dualAction (D.rank ρ) c hc hc') →
      ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac →
        ∃ I, TableJacquetData.ActualInduction.{t,v,k,i,g,max u r,o,w,u} D ρ d I ∧
          CuspidalDerivative (jac ρ d) I

end Langlands.Endoscopy.CoTempered
