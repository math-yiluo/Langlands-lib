import Langlands.Endoscopy.Classification.LocalPrincipalData

noncomputable section

namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis SimultaneousTransfer TwistedAubert
open scoped NNReal Classical
universe u v w i g r o a b d

namespace PrincipalCuts

variable {G : LocalGroup.{g}} {H : LocalGroup.{r}} {M : LocalGroup.{b}} {N : LocalGroup.{d}}
  {θ : MulAut G.X} {τ : MulAut M.X}

/-- The compatibility of a Levi orbit with the corresponding ambient orbit,
including the centralizer Haar measures and the commutator Jacobian. -/
def Descent.Extends (P : Descent G θ M τ) (x : Orbit M τ) (y : Orbit G θ) : Prop :=
  y.point = P.chart.j x.point ∧
    (∃ e : (TwistedSpace.ofAut τ).centralizer x.point ≃ₜ*
        (TwistedSpace.ofAut θ).centralizer y.point,
      (∀ m, (e m).val = P.chart.i m.val) ∧ MeasurePreserving e x.measure.dh y.measure.dh) ∧
    ∃ a : ℝ≥0, P.chart.Jacobian x.point a ∧
      (y.discriminant : ℂ) = (x.discriminant : ℂ) * P.chart.root x.point * a

/-- A pair of formal sums. The target has unit coefficients and the source
has its absolute transfer factors. -/
def Row.weights (R : Row G H θ) : (Orbit G θ →₀ ℂ) × (Orbit H 1 →₀ ℂ) :=
  (∑ x ∈ R.source, Finsupp.single x (R.factor x : ℂ),
   ∑ y ∈ R.target, Finsupp.single y (1 : ℂ))

/-- Send the two finite sets of a Levi row to ambient orbits, retaining each
coefficient and adding contributions at repeated orbits. -/
def Row.liftWeights (R : Row M N τ) (src : R.source → Orbit G θ)
    (tgt : R.target → Orbit H 1) : (Orbit G θ →₀ ℂ) × (Orbit H 1 →₀ ℂ) :=
  (∑ x : R.source, Finsupp.single (src x) (R.factor x.val : ℂ),
   ∑ y : R.target, Finsupp.single (tgt y) (1 : ℂ))

/-- Orbit and coefficient conditions without a quantifier over tests. Membership
in a single span uses the same linear combination on both sides. -/
def Row.Lifts (R : Row M N τ) (P : Descent G θ M τ) (Q : Descent H 1 N 1)
    (rows : Set (Row G H θ)) : Prop :=
  ∃ (src : R.source → Orbit G θ) (tgt : R.target → Orbit H 1),
    (∀ x, P.Extends x.val (src x)) ∧ (∀ y, Q.Extends y.val (tgt y)) ∧
    R.liftWeights src tgt ∈ Submodule.span ℂ (Row.weights '' rows)

end PrincipalCuts

namespace PacketTable.GLComparison
open PrincipalCuts

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}

/-- The geometric and coefficient conditions at all relevant Levi embeddings. -/
def PrincipalData.RowDescent (A : Y.PrincipalData) : Prop :=
  ∀ s hs, ∀ b ∈ weyl x.G s, ∀ R ∈ A.levis s hs b,
    R.Lifts (A.cut s hs).data (A.descent (project x.G s b)).data A.rows

/-- Parabolic descent of principal matching to the normalized constant terms. -/
def PrincipalDescentStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    (A : Y.PrincipalData), A.RowDescent → A.MatchesConstants

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
