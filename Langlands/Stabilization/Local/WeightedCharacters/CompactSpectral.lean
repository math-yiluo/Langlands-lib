import Langlands.Stabilization.Local.WeightedCharacters.CompactComparison
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.Exponential

/-! # Fourier coefficients and the tempered comparison for compact weighted characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory Filter
open scoped Topology

universe u v w x z r

/-- `e t` is the evaluation of the spectral parameter on the contour at the
chosen height. In the periodic case choose representatives on the contour. -/
def contourCoefficient {Ω : Type r} [MeasurableSpace Ω] (μ : Measure Ω) (e F : Ω → ℂ) : ℂ :=
  ∫ t, Complex.exp (-e t) * F t ∂μ

/-- Mœglin–Waldspurger X.4.2, pp. 1186–1188. Comparison after taking Fourier
coefficients, and equality of the compact tempered character with the continued
trace on each complex line parametrizing imaginary twists for real arguments. -/
def CompactSpectralStatement : Prop :=
  ∀ {Λ : Type w} [PartialOrder Λ] [Fintype Λ] {A : Λ → Tests.{u,v}} {B : Λ → Tests.{x,z}}
    (D : CharacterMaps A B) (θ : ∀ l, CompactSystem.Row A (B l).Q),
    (∀ l, D.compact.Recursion (D.phi l) (θ l)) →
    (∀ {Ω : Type r} [MeasurableSpace Ω] (μ : Measure Ω) (e : Ω → ℂ)
        (K : Ω → ∀ g, (A g).Test →ₗ[ℂ] ℂ) (J : ∀ g, (B g).Test →ₗ[ℂ] ℂ)
        (I : CompactSystem.Row B ℂ),
      D.ordinary.Recursion J I →
      (∀ g f, Integrable (fun t => Complex.exp (-e t) * K t g f) μ ∧
        contourCoefficient μ e (fun t => K t g f) = J g (D.incl g f)) →
      ∀ g (q : (A g).Q),
        Integrable (fun t => Complex.exp (-e t) * D.compactInvariant (K t) g q) μ ∧
        contourCoefficient μ e (fun t => D.compactInvariant (K t) g q) =
          CharacterMaps.comparison I θ g q) ∧
    ∀ (K : ℂ → ∀ g, (A g).Test →ₗ[ℂ] ℂ) (m : Λ) (τ : ℝ → (B m).Q →ₗ[ℂ] ℂ),
      (∀ g f, Meromorphic (fun s => K s g f)) →
      (∀ (t : ℝ) g, K t g = (τ t).comp (D.phi m g)) →
      ∀ g (q : (A g).Q),
        let F := fun s => D.compactInvariant (K s) g q
        Meromorphic F ∧ (∀ t : ℝ, F t = τ t (θ m g q)) ∧
        ∀ T : ℂ → ℂ, Meromorphic T → (∀ t : ℝ, T t = τ t (θ m g q)) →
          ∀ s, F =ᶠ[𝓝[≠] s] T ∧ (ContinuousAt F s → ContinuousAt T s → F s = T s)

end Langlands.Stabilization.Local.WeightedCharacters
