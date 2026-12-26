import Langlands.Stabilization.Local.WeightedReal.GermTranslation

/-! # Assembling logarithmic expansions from a spanning set -/

noncomputable section

open Langlands.Endoscopy.GeometricTransfer ArchTest
open scoped TensorProduct Manifold ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u v w t r s

/-- After evaluation on every translated test, a lift agrees weakly with the
prescribed residual family (the constant term less the proper Levi terms). -/
def RepresentsResidual {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E)
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Type w} [TopologicalSpace G] [ChartedSpace V G] [Group G]
    {B : Type t} [TopologicalSpace B] {p : G → B} {A : Space 𝓘(ℝ, V) G p}
    (h : TranslationStable A) (b : a → G)
    {X : Type r} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (π : A.tests →ₗ[ℂ] X) (D : Submodule ℂ (X →L[ℂ] ℂ))
    (F : A.tests → regular R a → ℂ) (z : logFunctions R a ⊗[ℂ] D) : Prop :=
  ∀ f : A.tests, WeaklyEquivalent R a
    (fun H => (evalLift R a D H z).val (π (translateTest h (b H.val) f))) (F f)

/-- The linearity step of MW V.6.2–6.4. Representability on a spanning set
suffices, and weak agreement characterizes every lift of the resulting germ. -/
def GermAssemblyStatement {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E)
    (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : Type w) [TopologicalSpace G] [ChartedSpace V G] [Group G] [LieGroup 𝓘(ℝ, V) ∞ G]
    (B : Type t) [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (p : G →* B) : Prop :=
  Continuous p → ∀ (A : Space 𝓘(ℝ, V) G p) (h : TranslationStable A) (b : a → G),
    ContMDiff 𝓘(ℝ, a) 𝓘(ℝ, V) ∞ b → b 0 = 1 → (∀ H x, Commute (b H) x) →
    ∀ (X : Type r) [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
      (π : A.tests →ₗ[ℂ] X), Continuous[A.topology, _] π → Function.Surjective π →
      ∀ (D : Submodule ℂ (X →L[ℂ] ℂ)) (Γ : Type s) [AddCommGroup Γ] [Module ℂ Γ]
        (S : Set Γ), Submodule.span ℂ S = ⊤ →
        ∀ F : Γ →ₗ[ℂ] (A.tests → regular R a → ℂ),
          (∀ γ ∈ S, ∃ z, RepresentsResidual R a h b π D (F γ) z) →
          ∃! ξ : Γ →ₗ[ℂ] (GermSpace R a ⊗[ℂ] D), ∀ γ z,
            toTensorGerm R a D z = ξ γ ↔ RepresentsResidual R a h b π D (F γ) z

end Langlands.Stabilization.Local.WeightedReal.LogGerms
