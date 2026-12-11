import Langlands.Representation.RealReductive.InfinitesimalFactorialBound

/-! # Invariance of the trace Casimir tensor -/

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- The Casimir tensor given by a trace-orthonormal basis adapted to the Cartan
decomposition is symmetric and invariant for the complex Lie algebra and for `K`. -/
def TraceCasimirTensorStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) {N : ℕ} (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (s : Fin N → ℝ), InfinitesimalBound.IsAdapted Y s →
    let a : Fin N → R.complexLieAlgebra := fun i => (1 : ℂ) ⊗ₜ[ℝ] Y i
    let b : Fin N → R.complexLieAlgebra := fun i => (s i : ℂ) • a i
    (∑ i, a i ⊗ₜ[ℂ] b i) = (∑ i, b i ⊗ₜ[ℂ] a i) ∧
    (∀ X : R.complexLieAlgebra,
      (∑ i, (⁅X, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅X, b i⁆)) = 0) ∧
    (∀ k : R.maximalCompact,
      (∑ i, R.harishChandraPair.ad k (a i) ⊗ₜ[ℂ] R.harishChandraPair.ad k (b i)) =
        ∑ i, a i ⊗ₜ[ℂ] b i)

end Langlands.RealReductive
