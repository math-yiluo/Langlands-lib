import Langlands.GroupScheme.Absolute.MaximalTorusPointsStatement
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Torus.WeylImageFinite
import Langlands.GroupScheme.Rational.RelativeWeylCharacterAction
import Langlands.GroupScheme.Torus.SplitReflection
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Mathlib.GroupTheory.Index

/-! # The Weyl quotient of the group of rational points -/

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Density promotes normalization on rational points to normalization on every test. -/
private theorem normalizer_le_normalizerPoints_of_algClosed {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} {S : CommGroupScheme (Spec (CommRingCat.of k))}
    (j : S.toGrp ⟶ G) (hj : IsMaximalTorus j) :
    Subgroup.normalizer ((SubgroupFunctor.range j).carrier
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))) : Set (rationalPoints G)) ≤ normalizerPoints j := by
  have : Smooth S.toGrp.X.hom := hj.1.smooth
  have : IsReduced S.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ S.toGrp.X.hom
  have : IsClosedImmersion j.hom.hom.left := hj.2.1
  let T := (SubgroupFunctor.range j).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  have hconj (g : rationalPoints G) (hg : g ∈ Subgroup.normalizer (T : Set (rationalPoints G))) :
      SubgroupFunctor.range (j ≫ (G.innerIso g).hom) ≤ SubgroupFunctor.range j := by
    apply SubgroupFunctor.range_le_of_algClosed_points hj.2.1
    intro x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
    exact (Subgroup.mem_normalizer_iff.mp hg _).mp (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
  intro g hg
  apply torusNormalizer_le_normalizerPoints j
  intro V a x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have h (z : rationalPoints G) (hz : z ∈ Subgroup.normalizer (T : Set (rationalPoints G))) :
      (a ≫ z) * (y ≫ j.hom.hom) * (a ≫ z)⁻¹ ∈ (SubgroupFunctor.range j).carrier V := by
    rw [comp_eq_constantPoint, ← comp_innerIso_hom, Category.assoc, ← Grp.comp_hom_hom]
    exact hconj z hz V (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
  refine ⟨h g hg, ?_⟩
  have hi := h g⁻¹ (Subgroup.inv_mem _ hg)
  rwa [GrpObj.comp_inv, inv_inv] at hi

theorem torusWeylPointsFinite : TorusWeylPointsFiniteStatement.{u} := by
  intro k _ _ G _ _ S j hj
  have : IsClosedImmersion j.hom.hom.left := hj.2.1
  have hs := hj.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  let : Finite (weylAction j).range := splitTorusWeylImageFinite k G S hs j hj.2.1
  have : (centralizerPoints j).IsFiniteRelIndex (normalizerPoints j) := by
    rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, Subgroup.finiteIndex_iff_finite_quotient,
      ← hs.weylAction_ker j]
    exact Finite.of_injective _ (QuotientGroup.quotientKerEquivRange (weylAction j)).injective
  have := Subgroup.isFiniteRelIndex_of_le_right (centralizerPoints j)
    (normalizer_le_normalizerPoints_of_algClosed j hj)
  rw [← Subgroup.finiteIndex_iff_finite_quotient, ← Subgroup.isFiniteRelIndex_iff_finiteIndex]
  apply Subgroup.isFiniteRelIndex_of_le_left _ (H := centralizerPoints j)
  intro g hg
  rw [Subgroup.mem_centralizer_iff]
  intro t ht
  obtain ⟨s, rfl⟩ := SubgroupFunctor.mem_range.mp ht
  have h := centralizerPoints_le_torusCentralizer j hg _ (𝟙 _) s
  rw [Category.id_comp] at h
  exact h.symm.eq

end Langlands.GroupScheme
