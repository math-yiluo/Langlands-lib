import Langlands.Stabilization.Local.WeightedReal.ContinuedWeight

/-! # Central translations of normalized chamber maps -/

noncomputable section

open Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers OperatorNormalization BanachWeight

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

/-- A translation invisible to every restricted root and preserving one
normalized chamber preserves every chamber map, block and continued weight. -/
def CentralWeightStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R →
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
      (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S), RankOneTransitions R a N →
    ∀ c : StrongDual ℝ a, (∀ α ∈ R, c (restrictedRoot a α) = 0) →
    (∃ P ∈ parabolics R a, ∀ x, N P (x + c) = N P x) →
    (∀ S ∈ parabolics R a, ∀ x, N S (x + c) = N S x) ∧
    ∀ A : Finset E, A ⊆ R → ∀ (r s : E → ℂ → ℂ) (x : StrongDual ℝ a),
      (∀ S ∈ parabolics R a, ∀ Λ, canonicalBlock a A r s N (x + c) 1 1 S Λ =
        canonicalBlock a A r s N x 1 1 S Λ) ∧
      (∀ Λ, weightedSum R a (canonicalBlock a A r s N (x + c) 1 1) Λ =
        weightedSum R a (canonicalBlock a A r s N x 1 1) Λ) ∧
      continuedWeight R a A r s N (x + c) = continuedWeight R a A r s N x

end Langlands.Stabilization.Local.WeightedReal
