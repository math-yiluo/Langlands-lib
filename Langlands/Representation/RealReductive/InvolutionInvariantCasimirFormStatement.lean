import Langlands.Representation.RealReductive.CasimirMultiplier

/-! # The trace Casimir form and algebra involutions -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The trace Casimir form is invariant under the negative of any ambient algebra
involution that restricts in this way to an endomorphism of the real Lie algebra. -/
def InvolutionInvariantCasimirFormStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (s : AlgebraInvolution ℝ 𝔸) (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra),
    (∀ X, (D X : 𝔸) = -s (X : 𝔸)) →
    ∃ B : R.CasimirForm,
      (∀ X Y, B.form X Y = involutionInvariantForm R.dagger (X : 𝔸) (Y : 𝔸)) ∧
      ∀ X Y, B.form (D X) (D Y) = B.form X Y

end Langlands.RealReductive
