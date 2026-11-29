import Langlands.GroupScheme.Rational.ReductiveRadicalDerivedProductStatement
import Langlands.GroupScheme.Rational.ReductiveRadicalCenterProof
import Langlands.GroupScheme.Reductive.CentralTorusSurjectivityProof
import Langlands.GroupScheme.SimplyConnected.DerivedCoverTorusProductSmoothReduction
import Langlands.GroupScheme.Derived.CentralIntersectionProof

/-! # Generation by the actual solvable radical and derived subgroup -/

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory

namespace Langlands.GroupScheme

/-- The actual radical and derived subgroup multiply onto the reductive group,
and their scheme-theoretic intersection is finite. -/
theorem reductiveRadicalDerivedProduct : ReductiveRadicalDerivedProductStatement.{u} := by
  intro k _ G R D r d hG hr hd
  let : IsClosedImmersion r.hom.hom.left := hr.1.isClosedSubgroup
  let : Mono r.hom.hom := Over.mono_of_mono_left _
  constructor
  · obtain ⟨Z, z, _, _, hZ, hz, hzc, hp⟩ := reductiveCentralTorusSurjectivity k G D d hG hd
    let : IsClosedImmersion z.hom.hom.left := hz
    let : Mono z.hom.hom := Over.mono_of_mono_left _
    obtain ⟨f, hf⟩ := SubgroupFunctor.exists_factor_of_range_le
      (ReductiveGeometricSolvableRadical.range_le_of_isSolvableRadical hr.1 Z z hZ hz hzc)
    have hcomp : Surjective ((f.hom.hom ⊗ₘ 𝟙 D.X).left ≫ (subgroupProductMap r d).left) := by
      change Surjective (((f.hom.hom ⊗ₘ 𝟙 D.X) ≫ subgroupProductMap r d).left)
      rw [subgroupProductMap_precomp_first, hf]
      exact ⟨hp⟩
    let := hcomp
    exact Surjective.of_comp (f.hom.hom ⊗ₘ 𝟙 D.X).left (subgroupProductMap r d).left
  · obtain ⟨_, hc, _⟩ := reductiveRadicalCenter k G R r hG hr
    obtain ⟨C, c, hcl, hC, hfin⟩ := derivedCentralIntersectionFiniteness k G D d hG hd
    let I := subgroupIntersection d r
    let i : I ⟶ D := subgroupIntersectionFst d r
    have hi : IsClosedSubgroup i := isClosedSubgroup_subgroupIntersectionFst d hr.1.isClosedSubgroup
    let : IsClosedImmersion i.hom.hom.left := hi
    let : Mono i.hom.hom := Over.mono_of_mono_left _
    let : IsClosedImmersion c.hom.hom.left := hcl
    let : Mono c.hom.hom := Over.mono_of_mono_left _
    have hle : SubgroupFunctor.range r ≤ center G := by
      rintro T _ ⟨x, rfl⟩
      exact hc T x
    have hic : SubgroupFunctor.range i ≤ SubgroupFunctor.range c := by
      dsimp only [i]
      rw [range_subgroupIntersectionFst, hC]
      exact SubgroupFunctor.comap_mono hle
    obtain ⟨f, hf⟩ := SubgroupFunctor.exists_factor_of_range_le hic
    have hcf : IsClosedImmersion (f.hom.hom.left ≫ c.hom.hom.left) := by
      change IsClosedSubgroup (f ≫ c)
      rwa [hf]
    let : IsClosedImmersion f.hom.hom.left := IsClosedImmersion.of_comp _ c.hom.hom.left
    let : IsFinite C.X.hom := hfin
    change IsFinite I.X.hom
    rw [← Over.w f.hom.hom]
    infer_instance

end Langlands.GroupScheme
