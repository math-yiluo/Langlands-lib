import Langlands.Stabilization.Local.WeightedReal.GermTranslation
import Langlands.Endoscopy.GeometricTransfer.KDiagram

/-! # Full-Levi approximation on real invariant and stable quotients -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GMFamily Langlands.GroupScheme Langlands.Endoscopy
open GeometricTransfer SimultaneousTransfer
open scoped CategoryTheory.MonObj TensorProduct ContDiff Manifold
  SimultaneousTransfer.PointInstances Transfer.Archimedean GeometricTransfer.RealStable

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E)
  (A : ArchOrbital.{0,0,0}) (T : a → A.tests.Test → A.tests.Test)

/-- Approximation on raw tests in fixed Haar coordinates, with the central
translation acting by pullback on the test. -/
def FullExpansion (D : Submodule ℂ (A.Q →L[ℂ] ℂ)) (d : D)
    (z : logFunctions R a ⊗[ℂ] D) : Prop :=
  ∀ f : A.tests.Test, WeaklyEquivalent R a
    (fun H => (evalLift R a D H z).val (A.proj (T H.val f)))
    (fun _ => d.val (A.proj f))

/-- Each coefficient has a representative giving the required expansion. -/
def IsFullApproximation {D₀ D : Submodule ℂ (A.Q →L[ℂ] ℂ)} (h : D₀ ≤ D)
    (ξ : D₀ →ₗ[ℂ] GermSpace R a ⊗[ℂ] D) : Prop :=
  ∀ d : D₀, ∃ z : logFunctions R a ⊗[ℂ] D, toTensorGerm R a D z = ξ d ∧
    FullExpansion R a A T D (Submodule.inclusion h d) z

/-- The top term is determined by the approximation property for any lift.
The coefficient map on a subspace is the inclusion under the root-free
identification. This also treats the identity when the two spaces coincide. -/
def FullGermLaw : Prop :=
  ∀ D : Submodule ℂ (A.Q →L[ℂ] ℂ),
    (∀ (d : D) (z : logFunctions R a ⊗[ℂ] D), FullExpansion R a A T D d z ↔
      toTensorGerm R a D z = toTensorGerm R a D (1 ⊗ₜ[ℂ] d)) ∧
    ∀ (D₀ : Submodule ℂ (A.Q →L[ℂ] ℂ)) (h : D₀ ≤ D),
      (∃! ξ, IsFullApproximation R a A T h ξ) ∧
      ∀ ξ, IsFullApproximation R a A T h ξ → (∀ α ∈ R, restrictedRoot a α = 0) →
          ∃ e : GermSpace R a ⊗[ℂ] D ≃ₗ[ℂ] D,
            (∀ z H, e (toTensorGerm R a D z) = evalLift R a D H z) ∧
            e.toLinearMap.comp ξ = Submodule.inclusion h

/-- MW V.6.2–6.4, full Levi. The displacement can be any smooth central
family through the identity, including an exponential in the split centre. -/
def RealFullApproximationStatement {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) : Prop :=
  (∀ {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G} (c : KOrbital.Component α),
    letI := c.affine
    letI := c.affineHom
    letI := c.finiteType
    letI := c.norm
    letI := c.normedSpace
    letI := c.charts
    letI := c.lie
    ∀ b : a → rationalPoints G, ContMDiff 𝓘(ℝ, a) 𝓘(ℝ, c.V) ∞ b → b 0 = 1 →
      (∀ H x, Commute (b H) x) →
      ∃ T : a → c.orbital.tests.Test → c.orbital.tests.Test,
        (∀ H f (x : rationalPoints G), c.orbital.value (T H f) x = c.orbital.value f (b H * x)) ∧
        FullGermLaw R a c.orbital T) ∧
  ∀ (Y : RealStable) (b : a → rationalPoints Y.J),
    ContMDiff 𝓘(ℝ, a) 𝓘(ℝ, Y.W) ∞ b → b 0 = 1 → (∀ H x, Commute (b H) x) →
    ∃ T : a → Y.orbital.tests.Test → Y.orbital.tests.Test,
      (∀ H f (x : rationalPoints Y.J), Y.orbital.value (T H f) x = Y.orbital.value f (b H * x)) ∧
      FullGermLaw R a Y.orbital T

#check RealFullApproximationStatement

end Langlands.Stabilization.Local.WeightedReal.LogGerms
