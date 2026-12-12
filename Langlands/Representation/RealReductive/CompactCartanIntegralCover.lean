import Langlands.Representation.RealReductive.FiniteCover
import Langlands.Representation.RealReductive.HarishChandraParameter

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- A finite central cover respecting the maximal compacts and exponentials on the two Cartans. -/
def IsCompactCartanCover
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G)
    {𝔹 : Type u} [Ring 𝔹] [Algebra ℝ 𝔹] [FiniteDimensional ℝ 𝔹]
    [TopologicalSpace 𝔹] [IsModuleTopology ℝ 𝔹]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (S : RealReductiveGroup 𝔹 H)
    (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (𝔰 : LieSubalgebra ℝ S.lieAlgebra)
    (p : H →* G) (e : 𝔰 ≃ₗ[ℝ] 𝔱) : Prop :=
  IsFiniteCentralCover p ∧ R.maximalCompact.comap p = S.maximalCompact ∧
  ∀ X : 𝔰, p (S.exp (X : S.lieAlgebra)) = R.exp (e X : R.lieAlgebra)

end Langlands.RealReductive
