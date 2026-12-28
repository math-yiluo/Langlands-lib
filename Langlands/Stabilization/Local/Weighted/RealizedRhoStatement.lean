import Langlands.Stabilization.Local.Weighted.ScaledRhoStatement

/-! # From rank-one coroot tests to the root data of the measured comparison -/

open Classical Langlands.GMFamily

universe u v w x y z

namespace Langlands.Stabilization.Local.Weighted

/-- Coroot directions and matching ordinary tests in the auxiliary groups give
root lines and equal ray sums in any common linear realization. -/
def RealizedRhoLaws : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (B : E → ℚ) (a : Submodule ℝ E),
    IsRootSet R → AdmissibleB R B → IsLeviSpace R a →
    let T := restrictedB R B a
    let U := (restrictedRoots a R).erase 0
    ∀ {K : Type v} [NontriviallyNormedField K] {M : Type w} [Group M]
      {G : Type x} [Group G] {W : U → Type y}
      [∀ β, NormedAddCommGroup (W β)] [∀ β, NormedSpace K (W β)]
      (D₀ : SplitRhoModel K M G U W)
      {H : T → Type x} [∀ β, Group (H β)]
      {V : ∀ β : T, ordinaryRootsAt R B a β.val → Type y}
      [∀ β γ, NormedAddCommGroup (V β γ)] [∀ β γ, NormedSpace K (V β γ)]
      (D : ∀ β : T, SplitRhoModel K M (H β) (ordinaryRootsAt R B a β.val) (V β))
      (m : M),
      (∀ β, ∃ s : ℝ, (D₀.tests β).coroot = s • β.val) →
      (∀ β γ, ∃ s : ℝ, ((D β).tests γ).coroot = s • γ.val) →
      let τ := D₀.ordinary m
      let ρ := scaledRhoSplit R B a D m
      (∀ β : T, β.val ∈ indivisibleRoots T → ∀ γ ∈ rationalRay U β.val,
        (D β).ordinary m γ = τ γ) →
      ∀ {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        (j : a →ₗ[ℝ] Z) (r t : Z → Z), Function.Injective j →
        (∀ β ∈ T, r (j β) = j (ρ β)) → (∀ β ∈ U, t (j β) = j (τ β)) →
        let T' := T.image j
        let U' := U.image j
        (∀ β ∈ T', ∃ s : ℝ, r β = s • β) ∧
        (∀ β ∈ U', ∃ s : ℝ, t β = s • β) ∧
        (∀ β ∈ T' ∪ U', ∑ γ ∈ rationalRay T' β, r γ = ∑ γ ∈ rationalRay U' β, t γ) ∧
        (∀ x ∈ T', ∃ α ∈ R, ∃ β ∈ U', x = ((B α : ℝ)⁻¹) • β) ∧
        (0 ∉ U') ∧
        ((∀ β ∈ indivisibleRoots U, (7 : ℕ) • β ∉ U) →
          ∀ β ∈ U', ∃ δ ∈ U', ∀ γ ∈ rationalRay U' β,
            ∃ n : ℕ, 0 < n ∧ n ≤ 6 ∧ γ = n • δ) ∧
        ((∀ α ∈ R, B α = 1) →
          (∀ β : T, ∀ γ ∈ rationalRay (ordinaryRootsAt R B a β.val) β.val,
            (D β).ordinary m γ = τ γ) → T' = U' ∧ ∀ β ∈ U', r β = t β)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.RealizedRhoLaws
