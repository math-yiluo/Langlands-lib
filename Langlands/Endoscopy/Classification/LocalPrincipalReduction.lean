import Langlands.Endoscopy.Classification.LocalPrincipalData

/-! # Principal Aubert comparison from Jacquet and induction compatibility -/

namespace Langlands.Endoscopy.Classification.LocalSystem
open BaseChange PacketTable
universe u v w i g r o a b d l

/-- Conditional reduction at a co-tempered key in the common local system. -/
def PrincipalReductionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    {K : Option (Quadratic W)} {n : ℕ} (U : (L.table K).AubertFamily.{u,v,w,i,g,r,o,l} n)
    (x : Key K) (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData}
    (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} (L.transfer K) (U.source x h c).swap H)
    (A : Y.PrincipalData), A.Normalized U.J → A.Jacquet → A.Induction →
      (L.transfer K).PrincipalAubert x U.J Y.transport.inputTrace Y.cuts

end Langlands.Endoscopy.Classification.LocalSystem
