import Langlands.Stabilization.Local.Archimedean.RealEndoscopicTrace
import Langlands.Stabilization.Local.Archimedean.PolynomialTraceSeparation
import Langlands.Stabilization.Local.Archimedean.LaplacianIntegration
import Langlands.Stabilization.Local.Archimedean.LaplacianPowers

/-! # The pointwise spectral expansion of real epsilon on a torus chart -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open scoped ContDiff
namespace Langlands.Stabilization.Local.Archimedean
universe w r k l p z x b y u a j t v

namespace WeylTrace
variable {F : Type} {S : AffineSpectrum.{0,0,0,0} F} (U : WeylTrace S)

/-- Polynomial growth, the bilinear symmetry and the convergent expansion. -/
def PointSolution (u : S.Coeff) (J : F → ℂ) : Prop :=
  U.PolynomialGrowth u ∧ S.Symmetric u ∧ S.Represents u J

/-- Evaluation of a central polynomial at an infinitesimal parameter
translated by the affine spectral variable. -/
def CentralSymbols {Z : Type v} (e : Z → S.Coeff) : Prop :=
  let _ := U.norm
  let _ := U.space
  (∃ (d : ℕ) (P : Z → MvPolynomial (Fin d) ℂ) (base : S.H → Fin d → ℂ)
    (lin : ∀ i, S.X i →L[ℝ] (Fin d → ℂ)), ∀ z i x,
      e z i x = MvPolynomial.eval (base i + lin i x) (P z)) ∧
    ∀ z g i x, e z (g • i) (S.move g i x) = e z i x

end WeylTrace

/-- The localized distributional identity for the Laplacian of order `t`
against functions smooth on the regular domain. -/
def LocalParametrix {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n)))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (X : EuclideanSpace ℝ (Fin n))
    (t : ℕ) (χ ψ : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∀ g, ContDiffOn ℝ ∞ g s → g X = (∫ y, χ y * g y ∂μ) +
    ∫ y, ψ y * constantCoefficientOperator (laplacianSymbol n ^ t) g y ∂μ

namespace RealKData.Torus.Chart
variable {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  {D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W} {Z : Type v} {q : D.K}
  {T : D.Torus Z q} (H : T.Chart) (K : CompactTranslates C) (h : D.AdmitsCorrection)

def finitePairing (φ : T.Space → ℂ) (f : K.classes) : ℂ :=
  ∫ y, φ y * T.value (D.epsilon h f.val) y ∂H.μ

/-- The finite differentiability form of the integrated expansion used in (8).
Only the values of `v` on tests of order `a` enter this condition. -/
def FiniteExpansion {S : AffineSpectrum.{0,0,0,0} K.classes} (U : WeylTrace S)
    (a : ℕ) (v : (T.Space → ℂ) → S.Coeff) : Prop :=
  ∀ φ, FiniteOrderTest T.domain a φ → U.PointSolution (v φ) (H.finitePairing K h φ)

end RealKData.Torus.Chart

/-- The explicit coefficient (9), with the powers indexed by `i = r - j`. -/
def pointCoefficient {n : ℕ} {Z F : Type*} {S : AffineSpectrum.{_,0,0,0} F}
    (e : Z → S.Coeff) (v : (EuclideanSpace ℝ (Fin n) → ℂ) → S.Coeff)
    (m r : ℕ) (z : ℕ → Z) (χ ψ : EuclideanSpace ℝ (Fin n) → ℂ) : S.Coeff :=
  v χ + ∑ i ∈ Finset.range r, e (z i) * v (torusLaplacian^[m * i] ψ)

/-- IX.8.7 (7)–(9) on one chart. The central equations and the realization
of epsilon are used on the open regular set only. -/
def RealPointTraceStatement : Prop :=
  LaplacianPowersStatement.{v} → LaplacianIntegrationStatement →
  RealEpsilonCenterStatement.{w,r,k,l,p,z,x,b,y,u,a,j,t,v} →
  AffineSeparationStatement.{0,0,0,0} → PolynomialTraceSeparationStatement →
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    {D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W} {Z : Type v} {q : D.K}
    (T : D.Torus Z q) (H : T.Chart) [H.μ.IsAddHaarMeasure]
    (K : CompactTranslates C) (h : D.AdmitsCorrection)
    {S : AffineSpectrum.{0,0,0,0} K.classes} (U : WeylTrace S)
    (act : Z → Module.End ℂ C.Q) (actK : Z → K.classes → K.classes) (e : Z → S.Coeff),
    FiniteCentreImage T.hc → T.Equations act →
    (∀ f : K.classes, D.Realizes f.val (D.epsilon h f.val)) →
    (∀ z f, (actK z f).val = act z f.val) →
    U.CentralSymbols e → (∀ z f, S.χ (actK z f) = e z * S.χ f) → U.Multipliers →
    ∃ r : ℕ, 0 < r ∧ ∀ m : ℕ, ∃ z : ℕ → Z,
      (∀ i, transposeSymbol T.n (T.hc (z i)) = T.hc (z i)) ∧
      laplacianSymbol T.n ^ (m * r) =
        ∑ i ∈ Finset.range r, T.hc (z i) * laplacianSymbol T.n ^ (m * i) ∧
      ∀ a v, H.FiniteExpansion K h U a v → ∀ X ∈ T.domain, ∀ χ ψ,
      FiniteOrderTest T.domain a χ → FiniteOrderTest T.domain (a + 2 * (m * (r - 1))) ψ →
      LocalParametrix T.domain H.μ X (m * r) χ ψ →
      let ξ := pointCoefficient (S := S) e v m r z χ ψ
      let J := fun f : K.classes => T.value (D.epsilon h f.val) X
      U.PointSolution ξ J ∧ ∀ u, U.PointSolution u J → u = ξ

end Langlands.Stabilization.Local.Archimedean
