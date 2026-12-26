import Langlands.Stabilization.Local.WeightedReal.ContinuedWeight
import Langlands.TraceFormula.Ordinary.WeightedCharacter.LeviWeights

/-! # Descent of the canonical weight on compact types -/

noncomputable section

open Filter Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers OperatorNormalization BanachWeight Classical
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Retain the individual fine roots with nonzero restriction to the coarse space. -/
def stageRoots (b : Submodule ℝ E) (A : Finset E) : Finset E :=
  A.filter fun α => restrictedRoot b α ≠ 0

/-- Translate a rank-one factor by the fine inducing parameter. -/
def stageFactor (a : Submodule ℝ E) (x : StrongDual ℝ a) (r : E → ℂ → ℂ) (α : E) : ℂ → ℂ :=
  r α ∘ (· + axis (x (restrictedRoot a α)))

/-- In a common compact model, induction in stages of the normalized maps
implies descent of the corrected operator sum and its trace against any test block. -/
def BlockDescentStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a b : Submodule ℝ E), IsRootSet R → IsLeviSpace R a → IsLeviSpace R b → b ≤ a →
    ∀ A : Finset E, A ⊆ R → (∀ α ∈ A, restrictedRoot a α ≠ 0) →
    ∀ r s : E → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r α) (s α)) →
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
      (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S), RankOneTransitions R a N →
      (∀ S ∈ parabolics R a, ∀ v, AnalyticOnNhd ℝ (fun x => N S x v) Set.univ) →
    ∀ (x : StrongDual ℝ a) {D : Finset E → Type z} [∀ Q, NormedAddCommGroup (D Q)]
      [∀ Q, InnerProductSpace ℂ (D Q)] (M : ∀ Q, StrongDual ℝ b → H ≃ₗᵢ[ℂ] D Q),
      (∀ Q ∈ parabolics R b, ∀ S ∈ parabolics R a, Q ⊆ S →
        ∃ t : K S ≃ₗᵢ[ℂ] D Q, ∀ Λ, (N S (x + extendParam b a Λ)).trans t = M Q Λ) →
      let B := stageRoots b A
      let r' := stageFactor a x r
      let s' := stageFactor a x s
      let C := canonicalBlock a A r s N x 1 1
      let C' := canonicalBlock b B r' s' M 0 1 1
      let W := continuedWeight R b B r' s' M 0
      (∀ α ∈ B, IsOppositePair (r' α) (s' α)) ∧
      (∀ Q ∈ parabolics R b, ∀ S ∈ parabolics R a, Q ⊆ S →
        ∀ Λ, C' Q Λ = C S (extendParam b a Λ)) ∧
      Tendsto (weightedSum R b C') (𝓝[regular R b] 0) (𝓝 W) ∧
      ∀ U : H →L[ℂ] H, ∀ ξ ∈ a ⊓ bᗮ, CentreReduction.IsGenericOffset R b (centralSpace R) a ξ →
        weightedBlock W U = ∑ L ∈ leviSpaces R a, (dDescent b (centralSpace R) a L : ℂ) *
          faceWeight R a (fun S Λ => weightedBlock (C S Λ) U)
            (descentSection R b (centralSpace R) ξ L)

end Langlands.Stabilization.Local.WeightedReal
