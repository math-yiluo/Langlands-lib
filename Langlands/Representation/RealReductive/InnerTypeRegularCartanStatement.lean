import Langlands.Representation.RealReductive.CartanSubgroupStatement

/-!
# Fixed Cartan subalgebras for regular elements in groups of inner type

The fixed Lie algebra determines a Cartan subgroup normalized by the centralizer.
Conjugation inside the zero group allows one to arrange θ-stability.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- The fixed algebra of every regular element of a group of inner type is Cartan.
For regular elements of the zero group the centralizer there normalizes the associated
Cartan subgroup, and some conjugate in the zero group has θ-stable fixed algebra. -/
def InnerTypeRegularCartanStatement {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  R.IsInnerType →
    (∀ g : G, R.IsRegular g → R.IsCartanSubalgebra (R.fixedSubalgebra g)) ∧
    (∀ γ : R.zeroGroup, R.IsRegular (γ : G) →
      Subgroup.centralizer {γ} ≤
        Subgroup.normalizer (R.cartanSubgroup (R.fixedSubalgebra (γ : G)) : Set R.zeroGroup) ∧
      ∃ x : R.zeroGroup, R.IsThetaStableCartan (R.fixedSubalgebra ((x * γ * x⁻¹ : R.zeroGroup) : G)))

end Langlands.RealReductive
