import Langlands.Stabilization.Local.Archimedean.RealTraceExtension

/-! # Smooth estimates on differences of auxiliary tests -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open scoped ContDiff
namespace Langlands.Stabilization.Local.Archimedean
universe w r k l p z x b y u a j t v
namespace RealKData.Torus
variable {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  {D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W} {Z : Type v} {q : D.K}
  {T : D.Torus Z q}

/-- A common finite sum of input seminorms in (4), allowing constants and
exponents depending on the spectral plane and derivative order. -/
def Chart.CommonEstimate (H : T.Chart) {F : Type} {S : AffineSpectrum.{0,0,0,0} F}
    (U : WeylTrace S) (m : ℕ) (u : T.Aux → S.Coeff) : Prop :=
  let _ := U.norm
  let _ := U.space
  ∃ P, T.Semi P ∧ ∀ i, ∀ j ≤ m, ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ φ x,
    H.control.δ φ ^ d * ‖iteratedFDeriv ℝ j (u φ i) x‖ ≤ C * P φ

end RealKData.Torus

/-- The difference version of IX.8.7 (4) from a common smooth estimate.
The subtraction identity also holds without the common estimate. -/
def TraceSupportEstimateStatement : Prop :=
  TraceEstimatesStatement.{0,0,0,0} → AffineSeparationStatement.{0,0,0,0} →
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    {D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W} {Z : Type v} {q : D.K}
    (T : D.Torus Z q) (H : T.Chart) [H.μ.IsAddHaarMeasure]
    (K : CompactTranslates C) (h : D.AdmitsCorrection)
    {S : AffineSpectrum.{0,0,0,0} K.classes} (U : WeylTrace S) (u : T.Aux → S.Coeff),
    (∀ f : K.classes, ContinuousOn (T.value (D.epsilon h f.val)) T.domain) →
    U.Solution H.control (H.epsilonPairing K h) u →
    (∀ φ ψ η : T.Aux, η.val = φ.val - ψ.val → u η = u φ - u ψ) ∧
    ∀ m, H.CommonEstimate U m u → ∃ a,
      U.JetEstimate H.disc a m (fun φ : T.Aux => φ.val) u

end Langlands.Stabilization.Local.Archimedean
