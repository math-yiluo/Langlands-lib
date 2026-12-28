import Langlands.Endoscopy.GeometricTransfer.ArchRay

/-! # Character separation for real orbital jets -/

noncomputable section
open Filter Langlands.Endoscopy.GeometricTransfer
open scoped Topology ContDiff
set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The multipliers have smooth one-sided extensions with the indicated
values at the endpoint. -/
def HasRayValuesAt {A : ArchOrbital.{0,0,0}} {I : Type}
    (b : I → A.tests.Index → ℂ) (μ : I → ℂ) (R : A.Ray) : Prop :=
  ∀ i, ∃ g : ℝ → ℂ, ContDiffAt ℝ ∞ g 0 ∧ g 0 = μ i ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g t = b i (R.point t)

/-- The span allows several rays and arbitrary finite jet orders at the same weight. -/
def rayWeightSpace (A : ArchOrbital.{0,0,0}) {I : Type}
    (b : I → A.tests.Index → ℂ) (μ : I → ℂ) : Submodule ℂ (A.Q →L[ℂ] ℂ) :=
  Submodule.span ℂ {δ | ∃ R : A.Ray, HasRayValuesAt (A := A) b μ R ∧ ∃ n, R.read n = δ}

/-- The character recovery step of MW V.2.1, p. 497, for finite expansions
in orbital Taylor coefficients with distinct joint multiplier values. -/
def RaySeparationStatement : Prop :=
  ∀ (A : ArchOrbital.{0,0,0}) (I J : Type) (T : I → A.Q →L[ℂ] A.Q)
    (b : I → A.tests.Index → ℂ),
    (∀ i p q, A.tests.eval p (T i q) = b i p * A.tests.eval p q) →
    ∀ (M : Submodule ℂ (A.Q →L[ℂ] ℂ)), (∀ i, ∀ δ ∈ M, δ.comp (T i) ∈ M) →
    ∀ (s : Finset J) (μ : J → I → ℂ), Set.InjOn μ (s : Set J) →
    ∀ δ : J → A.Q →L[ℂ] ℂ, (∀ j ∈ s, δ j ∈ rayWeightSpace A b (μ j)) →
      ((∑ j ∈ s, δ j) ∈ M ↔ ∀ j ∈ s, δ j ∈ M)

end Langlands.Stabilization.Local.WeightedReal
