import Langlands.Stabilization.Local.WeightedPadic.WeightedCharacter

/-! # Comparing continued weights on two chamber systems -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GMFamily Spectral WeightedPadic Filter TraceFormula.Ordinary.WeightedCharacter
open scoped _root_.Topology

universe u v w r t

/-- Compatibility of regular weight blocks under restriction of the height torus
and a change of the auxiliary parameter preserving chamber denominators. -/
def BlockRestrictionStatement : Prop :=
  ∀ {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {Y : Type w} [AddCommGroup Y] [Module ℝ Y] {Δ : AddSubgroup Y}
    {V V₀ : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₀] [Module ℂ V₀]
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {B₀ : Type t} [NormedAddCommGroup B₀] [InnerProductSpace ℝ B₀] [FiniteDimensional ℝ B₀]
    {R : Finset B} {a : Submodule ℝ B} {R₀ : Finset B₀} {a₀ : Submodule ℝ B₀},
    IsRootSet R → IsLeviSpace R a → IsRootSet R₀ → IsLeviSpace R₀ a₀ →
    ∀ (e : ↥(parabolics R a) ≃ ↥(parabolics R₀ a₀))
      (f : StrongDual ℝ a →L[ℝ] StrongDual ℝ a₀),
    (∀ (T : ↥(parabolics R a)) ℓ, theta a T.val ℓ = theta a₀ (e T).val (f ℓ)) →
    ∀ (p : RealTorus Λ → RealTorus Δ), Continuous p → IsOpenMap p →
    ∀ (D : WeightBlock.{v,u,r,0} Λ V a) (D₀ : WeightBlock.{w,u,t,0} Δ V₀ a₀)
      {S : Set (RealTorus Λ)} {S₀ : Set (RealTorus Δ)},
    IsOpen S → Dense S → Dense S₀ → D.Regular R S → D₀.Regular R₀ S₀ →
    ∀ i : D.H →L[ℂ] D₀.H,
    (∀ s ∈ S, p s ∈ S₀ → ∀ T : ↥(parabolics R a),
      ∃ (j : D.K T.val →L[ℂ] D₀.K (e T).val) (c d : ℂ), c ≠ 0 ∧ d ≠ 0 ∧
        ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a),
          (∀ x, j (D.J s T.val ℓ x) = c • D₀.J (p s) (e T).val (f ℓ) (i x)) ∧
          (∀ y, i (D.opp s T.val ℓ y) = d • D₀.opp (p s) (e T).val (f ℓ) (j y))) →
    ∀ s x, i (D.weight s x) = D₀.weight (p s) (i x)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.BlockRestrictionStatement
