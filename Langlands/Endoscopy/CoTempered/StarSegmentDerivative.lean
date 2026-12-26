import Langlands.Endoscopy.CoTempered.StarGeometricProjection
import Langlands.Endoscopy.CoTempered.AubertGLReflectionStatement

/-! # Derivative and induction for a positive segment exponent -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear AubertLevi
universe t v k i g r o w u

/-- Use the reflected general linear representation in the unprojected
series. At length at least two the two end terms have opposite nonzero
exponents, and only the inducing term survives projection. -/
def StarSegmentDerivativeStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
      (c : E ≃+* E) (hc : Continuous c) (hc' : Continuous c.symm)
      (attached : W → ∀ n, SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E) → Prop),
      D.SegAttached T attached → 0 < D.rank ρ → 2 ≤ d →
      D.Tower → D.FiniteInduction ρ d →
      D.GeometricSeries ρ d (SmoothRep.pullback (dualAction (D.rank ρ) c hc hc') (D.seg ρ d)) →
      (∀ H H' L, D.levi H (D.rank ρ) H' = some L → L.LiftConditions) →
      ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac →
        ∃ I, D.ActualInduction ρ d I ∧ CuspidalDerivative (jac ρ d) I

end Langlands.Endoscopy.CoTempered
