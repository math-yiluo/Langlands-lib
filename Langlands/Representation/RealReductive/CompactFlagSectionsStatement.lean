import Langlands.Geometry.Manifold.LinearLieGroup.ProductDecomposition

open Langlands.LinearLieGroup NormedSpace Topology Filter

set_option autoImplicit false

namespace Langlands.RealReductive

universe u

/-- Finite local sections for the identity component modulo a subgroup whose
Lie algebra, together with a compact subgroup's, spans the ambient Lie algebra. -/
def CompactFlagSectionsStatement
    {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [FiniteDimensional ℝ A] (G K P : Subgroup Aˣ) : Prop :=
  ∀ (hG : IsClosed (G : Set Aˣ)) (hK : IsCompact (K : Set Aˣ)) (hP : IsClosed (P : Set Aˣ)),
    K ≤ G → P ≤ G →
    lieSubmodule G hG ≤ lieSubmodule K hK.isClosed ⊔ lieSubmodule P hP →
    ∀ W : Submodule ℝ A, W ≤ lieSubmodule G hG →
      lieSubmodule G hG ≤ W ⊔ lieSubmodule P hP →
      ∃ (s : Finset K) (S : Set A), IsCompact S ∧
        ∀ g ∈ connectedComponent (1 : G), ∃ k ∈ s, ∃ α : A → A,
          ContDiffAt ℝ 1 α (g.val : A) ∧ α (g.val : A) ∈ S ∧
          ∀ᶠ y in 𝓝 g, α (y.val : A) ∈ W ∧
            ∃ p ∈ P, (k : Aˣ) * expUnit A (α (y.val : A)) * p = y.val

end Langlands.RealReductive
