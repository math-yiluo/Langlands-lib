import Langlands.Stabilization.Local.Weighted.Expansions.CorootVolume

/-! # Lifting unordered root sets under Levi restriction -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

/-- The sets containing one lift of each root of `A`, as in II.3.10 p. 298. -/
def rootLifts {I K : Type} (S : Finset (K → ℤ)) (res : (K → ℤ) → I → ℤ)
    (A : Finset (I → ℤ)) : Finset (Finset (K → ℤ)) :=
  S.powerset.filter (fun B => Set.InjOn res B ∧ B.image res = A)

/-- The split space attached to a lifted set by intersection of the
annihilators inside the split space of the smaller Levi. -/
def liftLevi {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Type}
    (aR : Submodule ℝ E) (b : (K → ℤ) → E) (B : Finset (K → ℤ)) : Submodule ℝ E :=
  (Submodule.span ℝ (Set.range fun β : B => b β))ᗮ ⊓ aR

/-- Product expansion by unordered lifts and the corresponding induction
formula for one upper root basis. The projection of the orbit vectors is
the input of II.1.7(11). -/
def LiftWeightStatement : Prop :=
  ∀ (I K : Type) (S : Finset (K → ℤ)) (res : (K → ℤ) → I → ℤ) (A : Finset (I → ℤ)),
    (∀ x : (K → ℤ) → ℝ, (∏ α ∈ A, ∑ β ∈ S with res β = α, x β) =
      ∑ B ∈ rootLifts S res A, ∏ β ∈ B, x β) ∧
    (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (aG aR aM : Submodule ℝ E) (χ : (I → ℤ) → Module.Dual ℝ E)
      (ψ : (K → ℤ) → Module.Dual ℝ E) (c ρ : (I → ℤ) → E) (b τ : (K → ℤ) → E),
      let U := (aM ⊓ aGᗮ : Submodule ℝ E)
      aG ≤ aM → aM ≤ aR →
      (∀ α ∈ A, IsNormalizedCoroot (χ α) (c α) ∧ c α ∈ U ∧ ∃ t : ℝ, ρ α = t • c α) →
      (∃ v : Module.Basis A ℝ U, ∀ α, (v α : E) = c α) →
      (∀ β ∈ S, res β ∈ A → IsNormalizedCoroot (ψ β) (b β) ∧ b β ∈ aR ⊓ aGᗮ ∧
        (∀ x ∈ U, ψ β x = χ (res β) x) ∧ ∃ t : ℝ, τ β = t • b β) →
      (∀ α ∈ A, ρ α = ∑ β ∈ S with res β = α, U.starProjection (τ β)) →
      (∀ B ∈ rootLifts S res A, descentD aG aR aM (liftLevi aR b B) ≠ 0) ∧
      basisWeight χ ρ A = ∑ B ∈ rootLifts S res A,
        descentD aG aR aM (liftLevi aR b B) * basisWeight ψ τ B)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.LiftWeightStatement
