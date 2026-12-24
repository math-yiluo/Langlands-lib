import Langlands.GroupScheme.Absolute.MaximalTorusPointsStatement
import Langlands.GroupScheme.Torus.EtaleLocalMaximalConjugacyProof
import Langlands.GroupScheme.IdentityComponentRationalQuotient

/-! # Conjugating the rational points of maximal tori -/

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false in
theorem maximalTorusPointsConjugacy : MaximalTorusPointsConjugacyStatement.{u} := by
  intro k _ _ G _ _ S S' j j' hj hj'
  obtain ⟨j₀, h₀, -⟩ := exists_isMaximalTorus_identityComponent hj
  constructor
  · intro x hx
    rw [SubgroupFunctor.mem_range] at hx ⊢
    obtain ⟨s, rfl⟩ := hx
    exact ⟨s ≫ j₀.hom.hom, by rw [← h₀, Grp.comp_hom_hom, Category.assoc]⟩
  obtain ⟨g, e, he, hg⟩ := maximalTorusConjugacy_in_identity G j' j hj' hj
  refine ⟨g, ?_, fun x => ?_⟩
  · have h : Set.range g.left ⊆ Set.range (identityComponentι G).hom.hom.left := by
      rw [IdentityComponent.range_identityComponentι]
      exact hg
    exact ⟨FiniteEtaleImage.liftOver (identityComponentι G).hom.hom g h,
      FiniteEtaleImage.liftOver_fac _ _ _⟩
  · rw [← SubgroupFunctor.range_iso_comp e j, ← he, SubgroupFunctor.mem_range,
      SubgroupFunctor.mem_range]
    apply exists_congr
    intro y
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self,
      mul_left_inj, mul_right_inj]

end Langlands.GroupScheme
