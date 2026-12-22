import Langlands.Stabilization.Local.Weighted.Expansions.Sigma

/-! # Testing the image of the stable induction quotient -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w y z

/-- Detection of stable values on tests whose restriction vanishes modulo the
stable kernel near the fibre. In particular a stable lift, if it exists, is unique. -/
def StableImageStatement : Prop :=
  ∀ (A : Tests.{u,v}) (p : Filter A.Index) (s : A.Index → A.Index →₀ ℂ)
    (T : Type w) [AddCommGroup T] [Module ℂ T] (r : T →ₗ[ℂ] A.Q),
    Function.Injective (stableInclusion p s r) ∧
    ∀ (V : Type y) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Function.Injective (stableCoefficient p s r V) ∧
      (∀ x, x ∈ LinearMap.range (stableCoefficient p s r V) ↔
        ∀ t, r t ∈ vanishing A p ⊔ stableKernel A s →
          testCoefficient V (orbitalTest p r) x t = 0) ∧
      ∀ (D : Type z) [AddCommGroup D] [Module ℂ D]
        (σ : D →ₗ[ℂ] V ⊗[ℂ] (geometricAt A p ⧸ orbitalAnn p r)),
        (∀ δ t, r t ∈ vanishing A p ⊔ stableKernel A s →
          testCoefficient V (orbitalTest p r) (σ δ) t = 0) ↔
        ∃! τ : D →ₗ[ℂ] V ⊗[ℂ] (stableFibre p s ⧸ stableAnn p s r),
          (stableCoefficient p s r V).comp τ = σ

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.StableImageStatement
