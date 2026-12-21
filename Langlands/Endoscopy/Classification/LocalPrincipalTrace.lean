import Langlands.Endoscopy.Classification.LocalPrincipalData

noncomputable section

namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison

open PrincipalCuts Aubert.General Aubert.ActualCutComplex TwistedAubert
universe u v w i g r o a b d

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}

/-- Matching the two chart roots with the actual normalizing characters
and fixing the ambient hypotheses for the trace formulas. -/
structure PrincipalData.TraceCharts (A : Y.PrincipalData) : Prop where
  ordinaryCountable : SecondCountableTopology (connected (B.group x)).X
  cutCountable : SecondCountableTopology (D.gl x).glGroup.X
  leviCountable : ∀ s hs, SecondCountableTopology (A.cut s hs).M.X
  involutive : Function.Involutive (D.gl x).twist
  unimodular : ∀ q ∈ standard x.G,
    letI := (A.ordinary q).na
    IsUnimodularModulus (A.ordinary q).U (A.ordinary q).closed
  ordinaryRoot : ∀ q ∈ standard x.G, ∀ m,
    ((A.descent q).data.chart.root m : ℂ) =
      (HaarModulus.closedHalfCharacter (A.ordinary q).U (A.ordinary q).closed
        (A.ordinary q).M (A.ordinary q).h.levi_le_normalizer m : ℂˣ)
  cutRoot : ∀ s hs m, ((A.cut s hs).data.chart.root m : ℂ) =
    (H.leviHalfModulus (Aubert.ActualCutComplex.shape s) ((A.cut s hs).e m) : ℂˣ)

/-- The two normalized induction trace formulas on principal data. -/
def PrincipalTraceStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    (A : Y.PrincipalData), A.TraceCharts → A.OrdinaryTrace ∧ A.CutTrace

end Langlands.Endoscopy.Classification.PacketTable.GLComparison
