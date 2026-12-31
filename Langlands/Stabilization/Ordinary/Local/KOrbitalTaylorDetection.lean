import Langlands.Stabilization.Ordinary.Local.KOrbitalTaylorPassage

/-! # Flat regular sums and finite Taylor formulas on a real semisimple fibre -/

noncomputable section
open Filter Topology Asymptotics Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital
open Langlands.Stabilization.Local.WeightedReal
open scoped ContDiff TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] KOrbital.Component.norm KOrbital.Component.normedSpace

variable {K : MW.KSpace} {A : Type} (C : KOrbital.Data K) (S : Set K.points)
  (W : A → ℝ → (Σ i, Regular (K.θ i)) →₀ ℂ)

/-- Scalar flatness at the positive endpoint. -/
def kRightFlat (v : ℝ → ℂ) : Prop :=
  ∀ n : ℕ, v =o[𝓝[>] (0 : ℝ)] fun t => t ^ n

/-- Flatness of the regular sums detects vanishing in the local test quotient. -/
def kTaylorDetection : Prop :=
  ∀ f : KOrbital.I C, (∀ a, kRightFlat (kOrbitalSum (W a)
      (fun p => (invariant C).tests.eval p f))) → f ∈ (invariant C).germKernel (locus S)

/-- The analytic hypotheses on a collection of weighted regular sums. -/
def kTaylorSampling : Prop :=
  (∀ a, kOrbitalApproach C S (W a)) ∧
  ∀ a (f : KOrbital.I C), ∃ g, kOrbitalExpansion (W a)
    (fun p => (invariant C).tests.eval p f) g

/-- Evaluation of a finite linear combination of Taylor coefficients. -/
def kTaylorSum (c : (A × ℕ) →₀ ℂ) (g : A → ℝ → ℂ) : ℂ :=
  ∑ i ∈ c.support, c i * RayJet.coeff (g i.1) i.2

/-- The same coefficients represent a distribution on all quotient tests. -/
def kTaylorFormula (d : geomOver C S) (c : (A × ℕ) →₀ ℂ) : Prop :=
  ∀ (f : KOrbital.I C) (g : A → ℝ → ℂ),
    (∀ a, kOrbitalExpansion (W a) (fun p => (invariant C).tests.eval p f) (g a)) →
    d.val f = kTaylorSum c g

/-- Evaluation of one geometric input, uniformly for all locally represented forms. -/
def kTaylorMeasured {J : Type} (O : J → Set K.points) (j : J)
    (d : geomOver C (O j)) (c : (A × ℕ) →₀ ℂ) : Prop :=
  ∀ v F, kRepresents C O v F →
    (∃ g : A → ℝ → ℂ, ∀ a, kOrbitalExpansion (W a) v (g a)) ∧
    ∀ (g : A → ℝ → ℂ), (∀ a, kOrbitalExpansion (W a) v (g a)) → ∀ m : DualMes C,
      F (kGeomInclude C O j (d ⊗ₜ[ℂ] m)) = m (vector C) * kTaylorSum c g

/-- Conditional recovery of the full measured summand, using a closed
jet model and detection by the regular sums. -/
def KOrbitalTaylorDetectionStatement : Prop :=
  ∀ (J A : Type) (K : MW.KSpace) (C : KOrbital.Data K), (∀ i, FiniteDimensional ℝ (C i).V) →
    ∀ (O : J → Set K.points) (j : J),
      (∀ i, OrbitRepresentatives (K.θ i) (part (O j) i)) →
      (invariant C).Coefficients.{0,0,0,0} (locus (O j)) →
      ∀ W : A → ℝ → (Σ i, Regular (K.θ i)) →₀ ℂ, kTaylorSampling C (O j) W →
        (kTaylorDetection C (O j) W ↔ ∀ d : geomOver C (O j),
          ∃ c, kTaylorFormula C (O j) W d c ∧ kTaylorMeasured C W O j d c) ∧
        (kTaylorDetection C (O j) W → ∀ v v' F F', kRepresents C O v F →
          kRepresents C O v' F' →
          (∀ a, kRightFlat (kOrbitalSum (W a) v - kOrbitalSum (W a) v')) →
          F.comp (kGeomInclude C O j) = F'.comp (kGeomInclude C O j))

end Langlands.Stabilization.Ordinary.Local
