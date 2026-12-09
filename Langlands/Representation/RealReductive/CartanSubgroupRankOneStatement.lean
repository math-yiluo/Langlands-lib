import Langlands.Representation.RealReductive.CartanSubgroupStatement
import Langlands.Representation.RealReductive.SplitRankOne

/-! # Cartan subgroups in split rank at most one -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory

universe u v

/-- The restriction of `CartanSubgroupStatement` to groups whose θ-stable Cartan subalgebras
have split rank at most one. -/
def CartanSubgroupRankOneStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsConnectedRealPoints →
    R.HasSplitRankAtMostOne →
      -- (a) conjugacy to θ-stable Cartan subalgebras, finitely many classes
      ((∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra 𝔥 →
          ∃ g : R.zeroGroup, R.IsThetaStableCartan (R.conjSubalgebra (g : G) 𝔥)) ∧
        ∃ S : Finset (LieSubalgebra ℝ R.lieAlgebra),
          (∀ 𝔥 ∈ S, R.IsCartanSubalgebra 𝔥) ∧
          ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra 𝔥 →
            ∃ 𝔥' ∈ S, ∃ g : R.zeroGroup, R.conjSubalgebra (g : G) 𝔥 = 𝔥') ∧
      -- (b) structure of θ-stable Cartan subgroups
      (∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
        (∀ x ∈ R.cartanSubgroup 𝔥, ∀ y ∈ R.cartanSubgroup 𝔥, x * y = y * x) ∧
        IsCompact (R.cartanCompactPart 𝔥 : Set R.zeroGroup) ∧
        ∃ V : Submodule ℝ R.lieAlgebra,
          (V : Set R.lieAlgebra) =
            {X | X ∈ 𝔥 ∧ X ∈ R.pSpace ∧ ∀ t : ℝ, R.exp (t • X) ∈ R.zeroGroup} ∧
          ∃ e : R.cartanCompactPart 𝔥 × V ≃ₜ R.cartanSubgroup 𝔥,
            ∀ (t : R.cartanCompactPart 𝔥) (X : V),
              (((e (t, X) : R.zeroGroup)) : G) = ((t : R.zeroGroup) : G) * R.exp X) ∧
      -- (c) the regular set and the Cartan subgroup of a regular element
      (IsOpen {γ : R.zeroGroup | R.IsRegular (γ : G)} ∧
        (∀ μ : Measure R.zeroGroup, μ.IsHaarMeasure → ∀ᵐ γ : R.zeroGroup ∂μ, R.IsRegular (γ : G)) ∧
        ∀ γ : R.zeroGroup, R.IsRegular (γ : G) →
          R.IsCartanSubalgebra (R.fixedSubalgebra (γ : G)) ∧
          γ ∈ R.cartanSubgroup (R.fixedSubalgebra (γ : G)) ∧
          (∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra 𝔥 →
            γ ∈ R.cartanSubgroup 𝔥 →
              R.cartanSubgroup 𝔥 = R.cartanSubgroup (R.fixedSubalgebra (γ : G))) ∧
          R.cartanSubgroup (R.fixedSubalgebra (γ : G)) ≤ Subgroup.centralizer {γ} ∧
          (R.cartanSubgroup (R.fixedSubalgebra (γ : G))).relIndex
            (Subgroup.centralizer {γ}) ≠ 0) ∧
      -- (d) finiteness of the Weyl groups
      (∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra 𝔥 →
        Finite (R.cartanWeylGroup 𝔥))

end Langlands.RealReductive
