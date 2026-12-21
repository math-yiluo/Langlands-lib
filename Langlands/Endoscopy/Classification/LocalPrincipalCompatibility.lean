import Langlands.Endoscopy.Classification.LocalPrincipalGeometricInduction
import Langlands.Endoscopy.Classification.LocalPrincipalCosets

namespace Langlands.Endoscopy.Classification.LocalSystem
open PacketTable PrincipalCuts Aubert.General
universe u v w i g r o a b d l

/-- Principal twisted Aubert transfer at a co-tempered key, with the
normalized classical dual and geometric hypotheses on the orbital rows. -/
def PrincipalCompatibilityStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    {K : Option (Quadratic W)} {n : ℕ} (U : (L.table K).AubertFamily.{u,v,w,i,g,r,o,l} n)
    (x : Key K) (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData}
    (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} (L.transfer K) (U.source x h c).swap H)
    (A : Y.PrincipalData) [SecondCountableTopology (connected ((L.table K).group x)).X],
    Function.Involutive ((L.transfer K).gl x).twist →
    (∀ q ∈ standard x.G, letI := (A.ordinary q).na
      IsUnimodularModulus (A.ordinary q).U (A.ordinary q).closed) →
    (L.transfer K).PresentsRows x A.rows → A.CosetDescent → A.FactorDescent →
    A.Normalized U.J →
      (L.transfer K).PrincipalAubert x U.J Y.transport.inputTrace Y.cuts

end Langlands.Endoscopy.Classification.LocalSystem
