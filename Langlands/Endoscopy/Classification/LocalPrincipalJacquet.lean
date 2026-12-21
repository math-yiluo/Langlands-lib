import Langlands.Endoscopy.Classification.LocalPrincipalData
import Langlands.Representation.Hecke.IntegratedConvolution

/-! # Principal Jacquet transfer by central translation -/

namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison
open BaseChange HarmonicAnalysis Filter PrincipalCuts
universe u v w i g r o a b d

/-- Descent of matching tests into the contracting region with the normalized
Casselman trace formulas there. The twists of central characters on the
ordinary side are allowed to depend on the Levi embedding. -/
def PrincipalData.DeepLifts
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    (A : Y.PrincipalData) : Prop :=
  ∀ s hs (φ : SchwartzBruhat (A.cut s hs).M.X)
    (ψ : ∀ b, SchwartzBruhat (A.ordinary (project x.G s b)).levi.X),
    (∀ b ∈ weyl x.G s, ∀ R ∈ A.levis s hs b, R.Matches φ (ψ b)) →
    ∃ (a : Subgroup.center (A.cut s hs).M.X)
      (a' : ∀ b, Subgroup.center (A.ordinary (project x.G s b)).levi.X)
      (χ : Bool → ℂˣ)
      (f : ℕ → {f : (D.L x).Coset → ℂ // (D.L x).test f})
      (t : ℕ → B.S.ConnectedTest (B.P x).group),
      (∀ᶠ n in atTop, (D.L x).matching (D.L x).principal (f n) (t n)) ∧
      (∀ᶠ n in atTop, Y.transport.inputTrace (f n) =
        (A.cut s hs).jac (Hecke.TestFunction.leftTranslate (a.val ^ n) φ)) ∧
      ∀ π : B.S.Irr (B.P x).group, ∀ᶠ n in atTop,
        B.S.theta _ π (t n).val = ∑ b ∈ weyl x.G s,
          (χ b : ℂ) ^ n * (A.ordinary (project x.G s b)).jac π
            (Hecke.TestFunction.leftTranslate ((a' b).val ^ n) (ψ b))

/-- Conditional form of the central-character argument in Xu's Jacquet comparison. -/
def JacquetStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H)
    (A : Y.PrincipalData), A.DeepLifts → A.Jacquet

end Langlands.Endoscopy.Classification.PacketTable.GLComparison
