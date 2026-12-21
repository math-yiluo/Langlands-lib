import Langlands.Stabilization.Local.Weighted.ScaledRho
import Langlands.Stabilization.Local.Weighted.RootIntervalsStatement

/-! # Locality and comparison of the scaled coefficients -/

open Classical Langlands.GMFamily

universe u v w x y

namespace Langlands.Stabilization.Local.Weighted

/-- The coefficient calculation in MW II.1.8(7) and (8). The leading vectors
for a common auxiliary system must use compatible realizations. -/
def ScaledRhoLaws : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (B : E → ℚ) (a : Submodule ℝ E) (b : Submodule ℝ a),
    IsRootSet R → AdmissibleB R B → IsLeviSpace R a →
    let T := restrictedB R B a
    let U := (restrictedRoots a R).erase 0
    (∀ α : b,
      let S := R.filter fun δ => ∃ n : ℤ,
        restrictedRoot b (restrictedRoot a (scaledRoot B δ)) = n • α
      let T' := restrictedB S B a
      T' = T.filter (fun β => ∃ n : ℤ, restrictedRoot b β = n • α) ∧
      (∀ β ∈ T', multipleRootsB S B a β = multipleRootsB R B a β) ∧
      ∀ c c' : a → a, (∀ β ∈ T', c β = c' β) →
        (∀ β ∈ T', splitRho T c β = splitRho T' c' β) ∧
        projectedRho b T (splitRho T c) α = projectedRho b T' (splitRho T' c') α) ∧
    (∀ β ∈ indivisibleRoots T, rationalRay T β = positiveMultiples T β ∧
      rationalRay (ordinaryRootsAt R B a β) β = rationalRay U β) ∧
    ∀ {K : Type v} [NontriviallyNormedField K] {M : Type w} [Group M]
      {H : T → Type x} [∀ β, Group (H β)]
      {V : ∀ β : T, ordinaryRootsAt R B a β.val → Type y}
      [∀ β γ, NormedAddCommGroup (V β γ)] [∀ β γ, NormedSpace K (V β γ)]
      (D : ∀ β : T, SplitRhoModel K M (H β) (ordinaryRootsAt R B a β.val) (V β))
      (u : M) (τ : a → a),
      (∀ β : T, β.val ∈ indivisibleRoots T → ∀ γ ∈ rationalRay U β.val,
        (D β).ordinary u γ = τ γ) →
      let ρ := scaledRhoSplit R B a D u
      let T₀ := (restrictedRoots b T).erase 0
      let U₀ := (restrictedRoots b U).erase 0
      (∀ β ∈ T ∪ U, ∑ γ ∈ rationalRay T β, ρ γ = ∑ γ ∈ rationalRay U β, τ γ) ∧
      (∀ α ∈ T₀ ∪ U₀, ∑ δ ∈ rationalRay T₀ α, scaledRho R B a D u b δ =
        ∑ δ ∈ rationalRay U₀ α, projectedRho b U τ δ)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.ScaledRhoLaws
