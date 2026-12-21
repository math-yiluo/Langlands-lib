import Langlands.Endoscopy.Classification.LocalPrincipalTerms
import Langlands.Endoscopy.Classification.LocalPrincipalSigns
import Langlands.Endoscopy.Classification.LocalAubertLevi
import Langlands.Endoscopy.Classification.LocalSystem

/-! # Principal transfer in parabolic coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis TwistedAubert Aubert Aubert.ActualCutComplex BaseChange
open scoped Classical
universe u v w i g r o a b d

namespace PrincipalCuts.Ordinary
variable {L : LocalGroup.{g}} (P : Ordinary.{g,r} L)

def jacSum : (L.Irr.{g,r} →₀ ℂ) →ₗ[ℂ] (SchwartzBruhat P.levi.X → ℂ) :=
  Finsupp.linearCombination ℂ (fun π f => P.jac π f)

def termSum : (L.Irr.{g,r} →₀ ℂ) →ₗ[ℂ] (SchwartzBruhat (connected L).X → ℂ) :=
  Finsupp.linearCombination ℂ (fun π f => P.term π f)
end PrincipalCuts.Ordinary

namespace PacketTable.GLComparison
open PrincipalCuts AubertFamily
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H)

/-- The parabolic charts and orbital data at one key. Only standard labels
and Weyl labels relevant to a stable cut will be used. -/
structure PrincipalData where
  ordinary : Label x.G → Ordinary.{g,r} (B.group x)
  descent : ∀ q, (ordinary q).Constant
  cut : ∀ s, reflect s = s → Y.CutLevi s
  rows : Set (Row (D.gl x).glGroup (connected (B.group x)) (D.gl x).twist)
  levis : ∀ s hs b, Set (Row (cut s hs).M (ordinary (project x.G s b)).levi (cut s hs).τ)

namespace PrincipalData
variable {Y} (A : Y.PrincipalData)

/-- The selected rows present exactly the given matching on connected tests. -/
def Presents : Prop :=
  ∀ f t, (D.L x).matching (D.L x).principal f t ↔
    ∀ R ∈ A.rows, R.Matches f (restrict (B.group x) t.val)

/-- The given duality has the connected Aubert normalization. -/
def Normalized (J : B.Duality) : Prop :=
  ∀ (π : B.S.Irr (B.P x).group) (t : B.S.ConnectedTest (B.P x).group),
    J.virtual (B.P x) 0 π t.val = ∑ q ∈ standard x.G,
      (-1 : ℂ) ^ splitRank x.G q * (A.ordinary q).term π (restrict (B.group x) t.val)

/-- The matching of constant terms for each relevant Levi embedding. -/
def MatchesConstants : Prop :=
  ∀ s hs f (t : B.S.ConnectedTest (B.P x).group),
    (∀ R ∈ A.rows, R.Matches f (restrict (B.group x) t.val)) →
    ∀ b ∈ weyl x.G s, ∀ R ∈ A.levis s hs b,
      R.Matches ((A.cut s hs).data.constant f)
        ((A.descent (project x.G s b)).data.constant (restrict (B.group x) t.val))

/-- The ordinary induction character formula on the Jacquet modules. -/
def OrdinaryTrace : Prop :=
  ∀ q ∈ standard x.G, ∀ (π : B.S.Irr (B.P x).group) (t : SchwartzBruhat (connected (B.group x)).X),
    (A.ordinary q).term π t = (A.ordinary q).jac π ((A.descent q).data.constant t)

/-- The twisted induction character formula with the unsigned cut operator. -/
def CutTrace : Prop :=
  ∀ s hs f, Y.cutTerm s f = (A.cut s hs).jac ((A.cut s hs).data.constant f)

/-- Compatibility on normalized Jacquet modules. The tests for the two
embeddings can be chosen independently even when the target parabolic agrees. -/
def Jacquet : Prop :=
  ∀ s hs (v : B.S.Irr (B.P x).group →₀ ℂ),
    (∀ f t, (D.L x).matching (D.L x).principal f t →
      Y.transport.inputTrace f = B.S.realize _ v t.val) →
    ∀ φ (ψ : ∀ b, SchwartzBruhat (A.ordinary (project x.G s b)).levi.X),
      (∀ b ∈ weyl x.G s, ∀ R ∈ A.levis s hs b, R.Matches φ (ψ b)) →
      (A.cut s hs).jac φ =
        ∑ b ∈ weyl x.G s, (A.ordinary (project x.G s b)).jacSum v (ψ b)

/-- Compatibility after normalized induction from a fixed stable cut. -/
def Induction : Prop :=
  ∀ s hs (v : B.S.Irr (B.P x).group →₀ ℂ),
    (∀ φ (ψ : ∀ b, SchwartzBruhat (A.ordinary (project x.G s b)).levi.X),
      (∀ b ∈ weyl x.G s, ∀ R ∈ A.levis s hs b, R.Matches φ (ψ b)) →
      (A.cut s hs).jac φ =
        ∑ b ∈ weyl x.G s, (A.ordinary (project x.G s b)).jacSum v (ψ b)) →
    ∀ f t, (D.L x).matching (D.L x).principal f t →
      Y.cutTerm s f = ∑ b ∈ weyl x.G s,
        (A.ordinary (project x.G s b)).termSum v (restrict (B.group x) t.val)

end PrincipalData
end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
