import Langlands.Stabilization.Local.Archimedean.RealSupportDetection
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # The archimedean estimate for cuspidal insertions in MW X.7.3 (7) -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.Analysis Langlands.GroupScheme
open Langlands.Endoscopy
open scoped Manifold ContDiff FourierTransform SchwartzMap
  SimultaneousTransfer.PointInstances Transfer.Archimedean

namespace Langlands.Stabilization.Local.RealEpsilonBound
open WeightedReal Langlands.Stabilization.Local.Archimedean

/-- Compact tests modulo regular twisted orbital integrals. -/
abbrev Compact (X : RealLevi) :=
  X.smoothTest ⧸ realSourceKernel X.V X.D X.orbital

/-- For compact tests of fixed left and right types, only finitely many
elliptic rows occur, uniformly over the height parameter. The types are
specified by a space of matrix coefficients on the translating group. -/
def FiniteTypes (X : RealLevi) {ι E : Type} (I : ι → E → Compact X →ₗ[ℂ] ℂ) : Prop :=
  ∀ W : Submodule ℂ (X.K → ℂ), W.FG → ∃ T : Finset ι, ∀ f : X.smoothTest,
    (∀ y, (fun k => f.val (X.r k y)) ∈ W) → ∀ i ∉ T, ∀ x,
      I i x ((realSourceKernel X.V X.D X.orbital).mkQ f) = 0

/-- Cut off the invariant class at the chosen height in Euclidean coordinates. -/
def slice (X : RealLevi) {E : Type}
    (b : E → ManifoldTestFunction 𝓘(ℝ, X.Z) X.Z) (q : X.Iac) (x : E) : Compact X :=
  quotientCutoffs X.V X.Z X.H (realSourceKernel X.V X.D X.orbital) q (b x)

/-- Pass from elliptic Schwartz coefficients of a finite cuspidal class to
uniform bounds in the twist and the size of the infinitesimal character. -/
def Statement : Prop :=
  ∀ (X : RealLevi) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃L[ℝ] X.Z) (b : E → ManifoldTestFunction 𝓘(ℝ, X.Z) X.Z),
    (∀ x, (b x).val (e x) = 1) →
    ∀ (q : X.Iac), q ∈ X.finiteClasses →
    ∀ (C : Submodule ℂ (Compact X)), (∀ x, slice X b q x ∈ C) →
    ∀ {ι Λ Z : Type} (I : ι → E → Compact X →ₗ[ℂ] ℂ)
      (J : Λ → E → Compact X →ₗ[ℂ] ℂ), FiniteTypes X I →
    (∀ i, ∃ φ : 𝓢(E, ℂ), ∀ x, I i x (slice X b q x) = φ x) →
    (∀ π, ∃ t : Finset ι, ∃ c : ι → ℂ,
      ∀ x, ∀ a ∈ C, J π x a = ∑ i ∈ t, c i * I i x a) →
    ∀ (act : Z → Module.End ℂ (Compact X)) (χ : ι → Z → ℂ) (ν : Λ → Z → ℂ),
    (∀ z, C ≤ C.comap (act z)) →
    (∀ z i x, ∀ a ∈ C, I i x (act z a) = χ i z * I i x a) →
    (∀ z π x, ∀ a ∈ C, J π x (act z a) = ν π z * J π x a) →
    (∀ i, {π | ν π = χ i}.Finite) →
    ∃ (T : Finset ι) (r : Λ → 𝓢(E, ℂ)),
      (∀ i ∉ T, ∀ x, I i x (slice X b q x) = 0) ∧
      (∀ π x, J π x (slice X b q x) = r π x) ∧
      (∀ π, r π ≠ 0 → ∃ i ∈ T, ν π = χ i) ∧ (Function.support r).Finite ∧
      ∀ m : Λ → ℝ, ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ π p,
        (1 + |m π| + ‖p‖)^N * (‖r π p‖ + ‖(𝓕 (r π)) p‖) ≤ B

#check FiniteTypes
#check slice
#check Statement

end Langlands.Stabilization.Local.RealEpsilonBound
