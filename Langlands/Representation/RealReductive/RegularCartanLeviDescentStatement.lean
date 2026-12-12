import Langlands.Representation.RealReductive.CartanLeviQuotientMeasure

/-! # Descent of regular elements to an elliptic Cartan of a Levi group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In a group of inner type a regular element of an elliptic Cartan subgroup is
elliptic regular. Every θ-stable Cartan determines a cuspidal parabolic for which
each regular Cartan element in the zero group splits into an elliptic regular
element in the zero group of the full Levi and a split exponential. -/
def RegularCartanLeviDescentStatement {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  R.IsInnerType → ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra,
    (R.IsEllipticCartan 𝔥 → ∀ γ : R.zeroGroup, γ ∈ R.cartanSubgroup 𝔥 → R.IsRegular (γ : G) →
      R.IsEllipticRegular (γ : G)) ∧
    (R.IsThetaStableCartan 𝔥 → ∃ P : ParabolicPair R, P.IsCuspidal ∧
      P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype ∧
      ∀ γ : R.zeroGroup, γ ∈ R.cartanSubgroup 𝔥 → R.IsRegular (γ : G) →
        ∃ (t : P.leviGroup.zeroGroup) (y : P.splitPartSlice),
          t ∈ P.leviGroup.cartanSubgroup (P.leviCartan 𝔥) ∧
          P.leviGroup.IsEllipticRegular (t : P.leviSubgroup) ∧
          γ = P.leviZeroInclusion t * P.splitSliceExp y)

end Langlands.RealReductive
