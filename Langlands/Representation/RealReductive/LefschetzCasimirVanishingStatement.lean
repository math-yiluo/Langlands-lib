import Langlands.Representation.RealReductive.Cohomology
import Langlands.Representation.RealReductive.InfinitesimalFactorialBound
import Mathlib.Algebra.Algebra.Spectrum.Basic

/-! # Casimir vanishing of the twisted Euler–Poincaré number -/

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

universe u v w w₂

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The twisted Euler–Poincaré number vanishes if one coefficient Casimir acts by a scalar
outside the spectrum of the other coefficient Casimir. The Casimir is formed from a basis
orthonormal for the trace form and adapted to the Cartan decomposition. -/
def LefschetzCasimirVanishingStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) {N : ℕ} (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (s : Fin N → ℝ), InfinitesimalBound.IsAdapted Y s →
    ∀ {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type w₂} [AddCommGroup F] [Module ℂ F]
    (ρ : Representation ℂ R.maximalCompact V)
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (τ : Representation ℂ R.maximalCompact F)
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F),
    (∀ k X x, ρ k (dπ X x) = dπ (R.harishChandraPair.ad k X) (ρ k x)) →
    (∀ k X y, τ k (dF X y) = dF (R.harishChandraPair.ad k X) (τ k y)) →
    ∀ c : ℂ,
    UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y s) = algebraMap ℂ (Module.End ℂ V) c →
    c ∉ spectrum ℂ (UniversalEnvelopingAlgebra.lift ℂ dF (R.casimir Y s)) →
    ∀ (L : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra)
      (A : V ⊗[ℂ] F →ₗ[ℂ] V ⊗[ℂ] F) (e : ℂ),
    R.HasTwistedEulerPoincare ρ dπ τ dF L A e → e = 0

end Langlands.RealReductive
