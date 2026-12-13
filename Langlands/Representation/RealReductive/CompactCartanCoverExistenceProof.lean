import Langlands.Representation.RealReductive.CompactCartanCoverExistenceStatement
import Langlands.Representation.RealReductive.FiniteCentralCoverLieEquiv
import Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-- The inverse differential carries a prescribed compact Cartan to a compact Cartan. -/
theorem compactCartanCoverExistence
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)
    {B : Type u} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (S : RealReductiveGroup B H) (p : H →* G) :
    CompactCartanCoverExistenceStatement R S p := by
  intro hp hK 𝔱 ht
  let D := hp.lieEquiv R S
  let 𝔰 := 𝔱.map D.symm.toLieHom
  let f : 𝔱 ≃ₗ⁅ℝ⁆ 𝔰 := D.symm.lieSubalgebraMap 𝔱
  have hcov : IsCompactCartanCover R S 𝔱 𝔰 p f.symm.toLinearEquiv := by
    refine ⟨hp, hK, fun X => ?_⟩
    obtain ⟨Y, rfl⟩ := f.surjective X
    change p (S.exp (D.symm Y)) = R.exp (f.symm (f Y) : R.lieAlgebra)
    rw [hp.map_exp R S, LieEquiv.symm_apply_apply]
    exact congrArg R.exp (D.apply_symm_apply (Y : R.lieAlgebra))
  let : 𝔱.IsCartanSubalgebra := ht.1
  refine ⟨𝔰, f.symm.toLinearEquiv, ⟨LieSubalgebra.isCartanSubalgebra_map D.symm 𝔱, ?_⟩, hcov⟩
  intro X hx
  apply (hcov.lieEquiv_mem_realKAlgebra_iff X).mp
  rw [hcov.lieEquiv_apply ⟨X, hx⟩]
  exact ht.2 (f.symm ⟨X, hx⟩).property

end Langlands.RealReductive
