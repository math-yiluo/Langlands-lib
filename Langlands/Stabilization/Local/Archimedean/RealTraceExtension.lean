import Langlands.Stabilization.Local.Archimedean.RealPointTrace
import Langlands.Stabilization.Local.Archimedean.TraceJetLimit
import Langlands.Stabilization.Local.Archimedean.FiniteTestApproximation

/-! # Finite differentiability in the integrated expansion of real epsilon -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open scoped ContDiff
namespace Langlands.Stabilization.Local.Archimedean
universe w r k l p z x b y u a j t v

/-- A positive lower bound for the discriminant on the support, capped at one. -/
def SupportFloor {E : Type} [TopologicalSpace E] (disc : E → ℝ) (δ : ℝ) (φ : E → ℂ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ ∀ x ∈ tsupport φ, δ ≤ disc x

/-- The difference form of the finite-order estimate with uniform order `a`
on the test side and plane-dependent constants on the coefficient side. -/
def WeylTrace.JetEstimate {E F B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : AffineSpectrum.{0,0,0,0} F} (U : WeylTrace S) (disc : E → ℝ)
    (a m : ℕ) (test : B → E → ℂ) (u : B → S.Coeff) : Prop :=
  let _ := U.norm
  let _ := U.space
  ∀ i, ∀ j ≤ m, ∃ c : ℝ, 0 < c ∧ ∃ d : ℕ, ∀ φ ψ δ R,
    SupportFloor disc δ (test φ) → SupportFloor disc δ (test ψ) →
    (∀ l ≤ a, ∀ x, dist (iteratedFDeriv ℝ l (test φ) x) (iteratedFDeriv ℝ l (test ψ) x) ≤ R) →
    ∀ x, dist (iteratedFDeriv ℝ j (u φ i) x) (iteratedFDeriv ℝ j (u ψ i) x) ≤ c / δ ^ d * R

/-- Extension step (3) of IX.8.7, given (4) on smooth tests in difference form. -/
def RealTraceExtensionStatement : Prop :=
  FiniteTestApproximationStatement → TraceJetLimitStatement →
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    {D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W} {Z : Type v} {q : D.K}
    (T : D.Torus Z q) (H : T.Chart) [H.μ.IsAddHaarMeasure]
    (K : CompactTranslates C) (h : D.AdmitsCorrection)
    {S : AffineSpectrum.{0,0,0,0} K.classes} (U : WeylTrace S)
    (u : T.Aux → S.Coeff) (a m : ℕ),
    ContinuousOn H.disc T.domain → (∀ x ∈ T.domain, 0 < H.disc x) →
    (∀ f : K.classes, ContinuousOn (T.value (D.epsilon h f.val)) T.domain) →
    U.columns.FiniteSupport → (∀ f i, Integrable (S.χ f i) (S.μ i)) →
    U.Solution H.control (H.epsilonPairing K h) u →
    U.JetEstimate H.disc a m (fun φ : T.Aux => φ.val) u →
    ∃ v : (T.Space → ℂ) → S.Coeff, H.FiniteExpansion K h U a v ∧
      (∀ φ : T.Aux, v φ.val = u φ) ∧
      (let _ := U.norm
       let _ := U.space
       ∀ φ, FiniteOrderTest T.domain a φ → ∀ i, ContDiff ℝ m (v φ i) ∧
         ∃ C : ℝ, ∀ x, ‖v φ i x‖ ≤ C) ∧
      U.JetEstimate H.disc a m
        (fun φ : {φ // FiniteOrderTest T.domain a φ} => φ.val) (fun φ => v φ.val)

end Langlands.Stabilization.Local.Archimedean
