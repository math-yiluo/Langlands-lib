import Langlands.Representation.RealReductive.CompactCartanIntegralCover

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-- Lift a prescribed compact Cartan along a finite central cover respecting the
chosen maximal compact subgroups. -/
def CompactCartanCoverExistenceStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)
    {B : Type u} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (S : RealReductiveGroup B H) (p : H →* G) : Prop :=
  IsFiniteCentralCover p → R.maximalCompact.comap p = S.maximalCompact →
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
    ∃ (𝔰 : LieSubalgebra ℝ S.lieAlgebra) (e : 𝔰 ≃ₗ[ℝ] 𝔱),
      S.IsCompactCartan 𝔰 ∧ IsCompactCartanCover R S 𝔱 𝔰 p e

end Langlands.RealReductive
