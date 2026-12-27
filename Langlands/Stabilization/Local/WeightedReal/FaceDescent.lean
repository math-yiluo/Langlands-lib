import Langlands.Stabilization.Local.WeightedReal.BlockDescent

/-! # Identification and summation of the Levi terms in compact type descent -/

noncomputable section

open Filter Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers OperatorNormalization BanachWeight Classical
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z t

/-- The weight for the Levi root system, using just its own correcting factors. -/
def leviBlockWeight {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) (A : Finset E)
    (r s : E → ℂ → ℂ) {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S) (x : StrongDual ℝ a) (Q : Finset E) : H →L[ℂ] H :=
  continuedWeight (K := fun S => K (Q ∪ S)) (leviRoots R Q) a (A ∩ leviRoots R Q)
    r s (fun S => N (Q ∪ S)) x

/-- The full face limit equals the intrinsic Levi weight. For a compatible system
in stages, summability of the contributing Levi traces gives the coarse trace sum. -/
def FaceDescentStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ A : Finset E, A ⊆ R → (∀ α ∈ A, restrictedRoot a α ≠ 0) →
    ∀ r s : E → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r α) (s α)) →
    ∀ {I : Type t} {H : I → Type v} [∀ i, NormedAddCommGroup (H i)]
      [∀ i, InnerProductSpace ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
      {K : I → Finset E → Type w} [∀ i S, NormedAddCommGroup (K i S)]
      [∀ i S, InnerProductSpace ℂ (K i S)]
      (N : ∀ i S, StrongDual ℝ a → H i ≃ₗᵢ[ℂ] K i S),
      (∀ i, RankOneTransitions R a (N i)) →
      (∀ i, ∀ S ∈ parabolics R a, ∀ v, AnalyticOnNhd ℝ (fun x => N i S x v) Set.univ) →
    ∀ (x : StrongDual ℝ a) (U : ∀ i, H i →L[ℂ] H i),
      let C := fun i => canonicalBlock a A r s (N i) x 1 1
      let V := fun i => leviBlockWeight R a A r s (N i) x
      (∀ i, ∀ Q ∈ faces R a,
        Tendsto (weightedSum (leviRoots R Q) a (fun S => C i (Q ∪ S)))
          (𝓝[regular (leviRoots R Q) a] 0) (𝓝 (V i Q)) ∧
        faceWeight R a (fun S Λ => weightedBlock (C i S Λ) (U i)) Q =
          weightedBlock (V i Q) (U i)) ∧
      ∀ b : Submodule ℝ E, IsLeviSpace R b → b ≤ a →
      ∀ {D : I → Finset E → Type z} [∀ i Q, NormedAddCommGroup (D i Q)]
        [∀ i Q, InnerProductSpace ℂ (D i Q)] (M : ∀ i Q, StrongDual ℝ b → H i ≃ₗᵢ[ℂ] D i Q),
        (∀ i, ∀ Q ∈ parabolics R b, ∀ S ∈ parabolics R a, Q ⊆ S →
          ∃ e : K i S ≃ₗᵢ[ℂ] D i Q, ∀ Λ, (N i S (x + extendParam b a Λ)).trans e = M i Q Λ) →
      ∀ ξ ∈ a ⊓ bᗮ, CentreReduction.IsGenericOffset R b (centralSpace R) a ξ →
      let d := dDescent b (centralSpace R) a
      let q := descentSection R b (centralSpace R) ξ
      let W := fun i => continuedWeight R b (stageRoots b A) (stageFactor a x r)
        (stageFactor a x s) (M i) 0
      ∀ J : Submodule ℝ E → ℂ,
        (∀ L ∈ leviSpaces R a, d L ≠ 0 → HasSum (fun i => weightedBlock (V i (q L)) (U i)) (J L)) →
        HasSum (fun i => weightedBlock (W i) (U i)) (∑ L ∈ leviSpaces R a, (d L : ℂ) * J L)

end Langlands.Stabilization.Local.WeightedReal
