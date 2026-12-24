import Langlands.Stabilization.Local.Weighted.Expansions.LeviRootRestriction
import Langlands.Stabilization.Local.Weighted.Expansions.RationalSpace

/-! # The scalar calculation for induction of logarithmic coefficients -/

noncomputable section
open Classical Filter Topology Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v

/-- Hypotheses on the root functionals, pairing-one coroots and orbit
vectors in II.3.10 for a lower orbit and one induced orbital generator. -/
structure OrbitProjection {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {I K : Type} [Fintype K] (D : LeviRootRestriction E I K)
    (χ : (I → ℤ) → Module.Dual ℝ E) (ψ : (K → ℤ) → Module.Dual ℝ E)
    (c ρ : (I → ℤ) → E) (τ : (K → ℤ) → E) : Prop where
  upper : ∀ α ∈ D.T, IsNormalizedCoroot (χ α) (c α) ∧ c α ∈ D.aM ⊓ D.aGᗮ ∧
    ∃ t : ℝ, ρ α = t • c α
  basis : ∀ A ∈ rootBases D.T D.n,
    ∃ v : Module.Basis A ℝ (D.aM ⊓ D.aGᗮ : Submodule ℝ E), ∀ α, (v α : E) = c α
  lower : ∀ β ∈ D.S, integralPull D.M β ∈ D.T →
    IsNormalizedCoroot (ψ β) (D.b β) ∧
    (∀ x ∈ (D.aM ⊓ D.aGᗮ : Submodule ℝ E), ψ β x = χ (integralPull D.M β) x) ∧
    ∃ t : ℝ, τ β = t • D.b β
  proj : ∀ α ∈ D.T, ρ α =
    ∑ β ∈ D.S with integralPull D.M β = α,
      (D.aM ⊓ D.aGᗮ : Submodule ℝ E).starProjection (τ β)

/-- Scalar identity on the logarithmic representatives of an orbital
generator, with the common-denominator variant for scaled roots. -/
def ClassInductionStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (I K : Type) [Fintype I] [Fintype K] (D : LeviRootRestriction E I K)
    (χ : (I → ℤ) → Module.Dual ℝ E) (ψ : (K → ℤ) → Module.Dual ℝ E)
    (c ρ : (I → ℤ) → E) (τ : (K → ℤ) → E), OrbitProjection D χ ψ c ρ τ →
    ∀ (J : Submodule ℤ (I → ℤ)) (F : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F],
    (∀ a : Torus F I, classSum F D.T D.n J (basisWeight χ ρ) a =
      ∑ L ∈ D.levis, ∑ J' ∈ D.above L J, (descentD D.aG D.aR D.aM L : ℂ) *
        classSum F (D.lower L) D.n J' (basisWeight ψ τ) (torusMap D.M a)) ∧
    (∀ N : ℕ, 0 < N → ∀ᶠ a : Torus F I in 𝓝 1,
      rationalClassSum F N D.T D.n J (basisWeight χ ρ) a =
        ∑ L ∈ D.levis, ∑ J' ∈ D.above L J, (descentD D.aG D.aR D.aM L : ℂ) *
          rationalClassSum F N (D.lower L) D.n J' (basisWeight ψ τ) (torusMap D.M a))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.ClassInductionStatement
