import Langlands.Stabilization.Local.Archimedean.RationalTheta
import Langlands.Stabilization.Local.WeightedReal.HeightFourier
import Langlands.Stabilization.Local.ChamberCutoff
import Mathlib.Analysis.Fourier.Inversion

/-! # Elliptic chamber cancellation for compact rational theta (MW IX.5.10) -/

noncomputable section
open Classical Finset Filter MeasureTheory Langlands.GMFamily
open Langlands.Endoscopy.SimultaneousTransfer
open scoped FourierTransform RealInnerProductSpace

namespace Langlands.Stabilization.Local.Archimedean
open WeightedReal

universe u v w t r y z

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- All positive root pairings in each chamber exceed the same threshold. -/
def DeepContours (b : ℝ) (ν : parabolics R a → a) : Prop :=
  ∀ P, ∀ α ∈ P.val, b < ⟪α, (ν P : E)⟫

/-- The chamber sum at height `X` with `B` the linear shifted height evaluations. -/
def chamberRead {V : Type t} [AddCommGroup V] [Module ℂ V]
    (ω : parabolics R a → a → ℝ) (B : a → a → V →ₗ[ℂ] ℂ)
    (ν : parabolics R a → a) (X : a) : V →ₗ[ℂ] ℂ :=
  ∑ P, (ω P X : ℂ) • B (ν P) X

/-- Regularity for Fourier inversion of a height function and its positive transform. -/
def InvertibleHeight [MeasurableSpace a] [BorelSpace a] (F : a → ℂ) : Prop :=
  Continuous F ∧ Integrable F ∧ Integrable (𝓕 F)

/-- Uniform version of IX.5.10. The compact pairing is independent of the shift.
The compact character identity and its inversion hypotheses are imposed on the leading
terms only. The conclusion also detects vanishing on compact values as used in IX.5.14. -/
def ChamberCancellationStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} [MeasurableSpace a] [BorelSpace a]
    (ω : parabolics R a → a → ℝ), Chamber.IsPartition ω →
    (∀ b : ℝ, ∃ ν : parabolics R a → a, DeepContours b ν) ∧
    ∀ {ι : Type w} [PartialOrder ι] [OrderBot ι] [Fintype ι] {A : ι → Tests.{v,y}}
      (C : CompactSystem A) {V : Type t} [AddCommGroup V] [Module ℂ V]
      (φ : ∀ G, (A G).Test →ₗ[ℂ] V) (j : (A ⊥).Q →ₗ[ℂ] V)
      {Rep : Type r} (B : Rep → a → a → V →ₗ[ℂ] ℂ)
      {κ : ι → Type z} (types : ∀ G, Finset (κ G) → Submodule ℂ (A G).Test),
      (∀ f, φ ⊥ f = j ((A ⊥).classOf f)) →
      (∀ π μ X q, B π μ X (j q) = B π 0 X (j q)) →
      (∀ π q, InvertibleHeight (fun X => B π 0 X (j q))) →
      (∀ L G, L < G → ∀ Ω, ∃ F, types G Ω ≤
        ((types L F).map (A L).classOf).comap (C.cφ L G)) →
      (∀ G, ⊥ < G → ∀ Ω, ∀ᶠ b in atTop, ∀ ν, DeepContours b ν →
        ∀ π f, f ∈ types G Ω →
        let U := fun X => chamberRead ω (B π) ν X (φ G f)
        InvertibleHeight U ∧ heightHat U = heightHat (fun X => B π 0 X (j (C.cφ ⊥ G f)))) →
      ∀ G, ⊥ < G →
        (∀ L, L < G → ∀ g, C.compactTheta φ L ((A L).classOf g) = rationalTheta C φ L g) →
        ∀ Ω,
          (∀ᶠ b in atTop, ∀ ν, DeepContours b ν → ∀ π f, f ∈ types G Ω →
            ∀ X, chamberRead ω (B π) ν X (rationalTheta C φ G f) = 0) ∧
          ∀ f ∈ types G Ω, ∀ q, rationalTheta C φ G f = j q →
            ∀ π X, B π 0 X (j q) = 0

end Langlands.Stabilization.Local.Archimedean
