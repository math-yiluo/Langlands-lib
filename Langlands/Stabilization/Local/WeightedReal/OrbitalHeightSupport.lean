import Langlands.Stabilization.Local.WeightedReal.OrbitalCutoff

/-! # Projected support under a change of orbital generators -/

noncomputable section

open Langlands.Analysis Filter
open scoped Manifold ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- A height occurs in the support precisely when every cutoff equal to one
near that height leaves a nonzero functional. Injective changes of generators
preserving their height eigenvalues preserve the projected support. -/
def OrbitalHeightSupportStatement
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (Y : Type*) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : Type*) [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
    [ChartedSpace V A] [IsManifold 𝓘(ℝ, V) ∞ A]
    (K : Y → A) (hK : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K)
    {T : Type*} (h : T → A) (O : T → ManifoldTestFunction 𝓘(ℝ, F) Y →ₗ[ℂ] ℂ) : Prop :=
  (∀ t b f, O t (multiplyByCutoff F V hK b f) = b.val (h t) * O t f) →
    (∀ (δ : orbitalSpan O) (a : A), a ∈ K '' orbitalTestSupport δ.val ↔
      ∀ b : ManifoldTestFunction 𝓘(ℝ, V) A, (∀ᶠ z in 𝓝 a, b.val z = 1) →
        δ.val.comp (multiplyByCutoff F V hK b) ≠ 0) ∧
    ∀ e : Module.End ℂ (orbitalSpan O), Function.Injective e →
      (∀ t b f, let ε := e ⟨O t, mem_orbitalSpan O t⟩
        ε.val (multiplyByCutoff F V hK b f) = b.val (h t) * ε.val f) →
      ∀ δ, K '' orbitalTestSupport (e δ).val = K '' orbitalTestSupport δ.val

#check OrbitalHeightSupportStatement

end Langlands.Stabilization.Local.WeightedReal
