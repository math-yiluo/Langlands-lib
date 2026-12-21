import Langlands.Endoscopy.Classification.LocalPrincipalData

/-! # Induction from matching constant terms and the character formulas -/

namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison
open BaseChange
universe u v w i g r o a b d

/-- Xu's induction step on the parabolic charts of a principal comparison. -/
def InductionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H)
    (A : Y.PrincipalData), A.Presents → A.MatchesConstants → A.OrdinaryTrace →
    A.CutTrace → A.Induction

end Langlands.Endoscopy.Classification.PacketTable.GLComparison
