import Langlands.GroupScheme.Rational.ReductiveCocenterRadicalQuotientStatement
import Langlands.GroupScheme.Rational.ReductiveRadicalCenterProof
import Langlands.GroupScheme.Rational.ReductiveRadicalDerivedProductProof
import Langlands.GroupScheme.DominantHomFaithfullyFlat
import Langlands.GroupScheme.SubgroupIntersectionKernelComparison
import Langlands.Geometry.Building.Kottwitz.CocenterCharacters

/-! # The radical presents the same fppf cocenter quotient -/

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- The map from the actual geometric solvable radical to the cocenter is the
fppf quotient by its intersection with the derived subgroup. -/
theorem reductiveCocenterRadicalQuotient : ReductiveCocenterRadicalQuotientStatement.{u} := by
  intro k _ G R D r d hG hr hd Q q hQ hq
  obtain ⟨ht, _, _⟩ := reductiveRadicalCenter k G R r hG hr
  let : IsAffineHom Q.X.hom := hQ.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : Surjective (subgroupProductMap r d).left :=
    (reductiveRadicalDerivedProduct k G R D r d hG hr hd).1
  let : Surjective q.hom.hom.left := hq.2.1
  have hdq : d.hom.hom ≫ q.hom.hom = 1 := by
    simpa only [Grp.comp_hom_hom, Grp.Hom.hom_one, Mon.Hom.hom_one] using
      congrArg (fun f => f.hom.hom) (hd.comp_eq_one q)
  have he : subgroupProductMap r d ≫ q.hom.hom =
      fst R.X D.X ≫ (r ≫ q).hom.hom := by
    simp only [subgroupProductMap, MonObj.mul_comp, Category.assoc, hdq,
      MonObj.comp_one, mul_one, Grp.comp_hom_hom]
  let : Surjective ((fst R.X D.X).left ≫ (r ≫ q).hom.hom.left) := by
    change Surjective (fst R.X D.X ≫ (r ≫ q).hom.hom).left
    rw [← he]
    change Surjective ((subgroupProductMap r d).left ≫ q.hom.hom.left)
    infer_instance
  let hsurj : Surjective (r ≫ q).hom.hom.left :=
    Surjective.of_comp (fst R.X D.X).left (r ≫ q).hom.hom.left
  let : IsAffineHom R.X.hom := ht.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : Smooth R.X.hom := ht.smooth
  let : Smooth Q.X.hom := hQ.smooth
  let : IsReduced Q.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      k Q.X.left Q.X.hom
  let : IsDominant (r ≫ q).hom.hom.left := inferInstance
  let : IsSchemeTheoreticallyDominant (r ≫ q).hom.hom.left :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  have hflat := (DominantHom.flat_surjective (r ≫ q)).1
  have hlft : LocallyOfFiniteType (r ≫ q).hom.hom.left := by
    have : LocallyOfFiniteType ((r ≫ q).hom.hom.left ≫ Q.X.hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp _ Q.X.hom
  let : IsLocallyNoetherian Q.X.left := LocallyOfFiniteType.isLocallyNoetherian Q.X.hom
  let c : Geometry.Building.Kottwitz.Cocenter k G :=
    ⟨Q, q, hQ, by simpa only [hd.2] using hq⟩
  refine ⟨⟨hflat, hsurj, inferInstance, ?_⟩,
    ⟨c.characterRestrict_injective hG, c.characterRestrict_surjective hG⟩⟩
  rw [range_kernelι_comp_eq_comap, hq.2.2.2, range_subgroupIntersectionFst_eq_comap]

end Langlands.GroupScheme
