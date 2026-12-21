import Langlands.Endoscopy.Weighted.ParabolicComparison
import Langlands.Endoscopy.Weighted.TwistedUnitIntegral

/-! # Integration of a separated weight in parabolic coordinates -/

noncomputable section
open MeasureTheory Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {A : Subgroup M} {H : Subgroup G}

/-- Keep the character and a separate compact coefficient inside the integral.
The commutator Jacobian is accounted for on the ambient side. -/
def ParabolicMeasures.compactConstant (D : ParabolicMeasures B C A H)
    (ω : G →* ℂˣ) (c : D.P.K → ℂ) (f : X → ℂ) (y : Y) : ℂ :=
  ∫ z : D.P.U × D.P.K, f (B.conj z.2.val (B.right (D.P.j y) z.1.val)) *
    (ω z.2.val : ℂ) * c z.2 ∂D.P.du.prod D.P.dk

/-- The separated compact coefficient preserves the test space. The integral
identity only needs separation on the support of the ambient integrand. -/
def ParabolicIntegralStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} {A : Subgroup M} {H : Subgroup G}
    (D : ParabolicMeasures B C A H)
    (ω : G →* ℂˣ), Continuous (fun g => (ω g : ℂ)) →
    ∀ (c : D.P.K → ℂ), Continuous c → ∀ f : SchwartzBruhat X,
    let g := D.compactConstant ω c f
    (IsLocallyConstant g ∧ HasCompactSupport g) ∧
    ∀ (p : Y) (hl : A ≤ C.centralizer p) (hr : H ≤ B.centralizer (D.P.j p))
      (a : ℝ≥0), D.P.Jacobian p a → D.P.U ≤ ω.ker →
    ∀ (hω : ∀ h : H, ω h = 1) (v : M → ℂ) (w : G → ℂ)
      (hv : ∀ h : A, ∀ m, v (h.val * m) = v m) (hw : ∀ h : H, ∀ x, w (h.val * x) = w x),
    (∀ (m : M) (n : D.P.U) (k : D.P.K),
      let x := D.P.i m * (n.val * k.val)
      f (B.conj x (D.P.j p)) ≠ 0 → w x = v m * c k) →
    let F := twistedIntegrand B (D.P.j p) H hr ω hω f w hw
    let L := twistedIntegrand C p A hl (ω.comp D.P.i.toMonoidHom)
      (fun h => by change ω (D.P.i h.val) = 1; rw [← D.he h]; exact hω (D.e h)) g v hv
    Integrable F D.r.ν → Integrable L D.l.ν ∧
      (a : ℂ) * (∫ q, F q ∂D.r.ν) = ∫ q, L q ∂D.l.ν

end Langlands.Endoscopy.Weighted.Unramified
