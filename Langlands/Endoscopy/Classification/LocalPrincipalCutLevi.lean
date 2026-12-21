import Langlands.Endoscopy.Classification.LocalPrincipalTerms

namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison

open Aubert Aubert.ActualCutComplex TwistedAubert
universe u v w i g r o a b d

/-- Existence of the normalized chart and admissible Jacquet module for every
reflection-stable cut in the target coordinates of a GL comparison. -/
def CutLeviStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H),
    Function.Involutive (D.gl x).twist →
    ∀ s : Cuts x.G.degree, reflect s = s → Nonempty (Y.CutLevi s)

end Langlands.Endoscopy.Classification.PacketTable.GLComparison
