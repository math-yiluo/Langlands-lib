import Langlands.Stabilization.Local.WeightedReal.PairedNormalization

/-! # Analytic continuation of the finite type weight on the unitary axis -/

noncomputable section

open Filter Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers OperatorNormalization BanachWeight
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

/-- The canonical weight on a compact type, including singular base parameters. -/
def continuedWeight {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) (A : Finset E)
    (r s : E → ℂ → ℂ) {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S) (x : StrongDual ℝ a) : H →L[ℂ] H :=
  limitOp R a (canonicalBlock a A r s N x 1 1)

open PairedNormalization in
/-- The block weight obtained from the regularized quotient is analytic,
agrees with the original paired formula on the dense regular set, and
continues its trace after multiplication by an analytic test matrix. -/
def ContinuedWeightStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ A : Finset E, A ⊆ R → (∀ α ∈ A, restrictedRoot a α ≠ 0) →
    ∀ r s : E → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r α) (s α)) →
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
      (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S), RankOneTransitions R a N →
      (∀ S ∈ parabolics R a, ∀ z, AnalyticOnNhd ℝ (fun x => N S x z) Set.univ) →
      let W := continuedWeight R a A r s N
      let J := forward a A r N
      let J' := backward a A s N
      Dense (regularAxis a A r s) ∧
      (∀ x, Tendsto (weightedSum R a (canonicalBlock a A r s N x 1 1))
        (𝓝[regular R a] 0) (𝓝 (W x))) ∧
      AnalyticOnNhd ℝ W Set.univ ∧
      (∀ x ∈ regularAxis a A r s, RegularWeight.RegularData R a (J x) (J' x) ∧
        W x = RegularWeight.weight R a (J x) (J' x)) ∧
      (∀ U : StrongDual ℝ a → H →L[ℂ] H, Continuous U →
        (∀ x ∈ regularAxis a A r s, U x = RegularWeight.weight R a (J x) (J' x)) → U = W) ∧
      ∀ B : StrongDual ℝ a → H →L[ℂ] H, AnalyticOnNhd ℝ B Set.univ →
        AnalyticOnNhd ℝ (fun x => weightedBlock (W x) (B x)) Set.univ

end Langlands.Stabilization.Local.WeightedReal
