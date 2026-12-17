import Langlands.Endoscopy.Weighted.WeightedForms
import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Langlands.Analysis.Local.QuotientNormalizingFunction
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.LocallyConstant.Basic

/-! # From the regular integral to the hyperspecial weighted form -/

noncomputable section
open MeasureTheory Langlands.Endoscopy.SimultaneousTransfer Langlands.QuotientIntegration

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t l

/-- The chosen point gives a twisted unit. Any origin in the same coset
with the same subgroup gives the same locally constant compactly supported test. -/
def UnitTestStatement : Prop :=
  ∀ (A : Tests.{u,v}) (R : Ordinary A) [T2Space R.G] [TopologicalSpace R.X],
    R.space.IsTopological →
    (∃ U : TwistedUnit R.space, U.K = R.measure.K ∧ U.origin = R.point) ∧
    ∀ U : TwistedUnit R.space, U.K = R.measure.K → U.origin ∈ R.coset →
      U.test R.space = (R.coset.indicator fun _ => 1) ∧
      IsLocallyConstant (U.test R.space) ∧ HasCompactSupport (U.test R.space)

/-- Two quotient frames for the same twisted unit and connected centralizer.
It suffices to compare subgroup volumes on a single compact open subgroup. -/
def UnitMeasuresStatement : Prop :=
  ∀ (G X : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (B : TwistedSpace G X) (U : TwistedUnit B) (H : Subgroup G)
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace (LeftQuotient H)]
    [BorelSpace (LeftQuotient H)] (dg dg' : Measure G)
    (dh dh' : Measure H) [dh.IsMulRightInvariant] [dh'.IsMulRightInvariant]
    (ν ν' : Measure (LeftQuotient H)),
    UnitQuotientMeasures B U H dg dh ν → UnitQuotientMeasures B U H dg' dh' ν' →
    ∀ C : Subgroup H, IsOpen (C : Set H) → IsCompact (C : Set H) →
      dh (C : Set H) = dh' (C : Set H) → dg = dg' ∧ dh = dh' ∧ ν = ν'

/-- A regular integral presentation of a scalar in the coordinates of a
weighted form. On the distribution side use the defining regular formula
for test functions. On the scalar side use the twisted integral of the unit. -/
def IsUnitEvaluation (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : Tests.{u,v}} (R : Ordinary A)
    [TopologicalSpace R.X] (γ : Module.Dual ℂ A.Q) (δ : R.X) (H : Subgroup R.G) (z : ℂ) : Prop :=
  ∃ (U : TwistedUnit R.space) (_ : U.K = R.measure.K) (_ : U.origin ∈ R.coset)
    (L : Type l) (_ : AddCommGroup L) (_ : Module F L) (_ : FiniteDimensional F L)
    (σ : L ≃ₗ[F] L) (hH : H ≤ R.space.centralizer δ)
    (_ : MeasurableSpace H) (_ : BorelSpace H)
    (_ : MeasurableSpace (LeftQuotient H)) (_ : BorelSpace (LeftQuotient H))
    (dg : Measure R.G) (dh dh' : Measure H)
    (_ : dh.IsMulRightInvariant) (_ : dh'.IsMulRightInvariant)
    (ν ν' : Measure (LeftQuotient H)) (C : Subgroup H)
    (ω : R.G →* ℂˣ) (hω : ∀ h : H, ω h = 1)
    (E : Type w) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (Φ : Finset E) (a : Submodule ℝ E)
    (height : R.G → Finset E → a)
    (hv : ∀ h : H, ∀ g, twistedWeight Φ a (height (h.val * g)) = twistedWeight Φ a (height g)),
    UnitQuotientMeasures R.space U H R.measure.μ dh ν ∧
    UnitQuotientMeasures R.space U H dg dh' ν' ∧
    IsOpen (C : Set H) ∧ IsCompact (C : Set H) ∧ dh (C : Set H) = dh' (C : Set H) ∧
    (∀ f : R.X → ℂ, IsLocallyConstant f → HasCompactSupport f →
      let φ := twistedIntegrand R.space δ H hH ω hω f (fun g => twistedWeight Φ a (height g)) hv
      Integrable φ ν ∧ R.J R.measure.μ f γ =
        (twistedDiscriminantFactor F σ : ℂ) * ∫ q, φ q ∂ν) ∧
    z = twistedUnitIntegral R.space F σ U δ H hH ν' ω hω Φ a height hv

/-- Specialize at the unit and extend from individual presentations to
finite linear combinations in the distribution and value coordinates. -/
def UnitSpanStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (A : Tests.{u,v}) (R : Ordinary A)
    [T2Space R.G] [LocallyCompactSpace R.G] [SecondCountableTopology R.G] [TopologicalSpace R.X],
    R.space.IsTopological → ∀ (γ : Module.Dual ℂ A.Q) (z : ℂ),
      (γ, z) ∈ Submodule.span ℂ {p : Module.Dual ℂ A.Q × ℂ |
        ∃ δ H, IsUnitEvaluation.{u,v,w,t,l} F R p.1 δ H p.2} → R.r γ = z

def UnitEvaluationStatement : Prop :=
  UnitTestStatement.{u,v} ∧ UnitMeasuresStatement.{u} ∧ UnitSpanStatement.{u,v,w,t,l}

end Langlands.Endoscopy.Weighted.Unramified
