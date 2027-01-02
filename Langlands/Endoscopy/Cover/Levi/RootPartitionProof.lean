import Langlands.Endoscopy.Cover.Levi.RootPartition
import Langlands.Endoscopy.Cover.ComparisonRootsProof
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.RelativeLevi.MaximalTori
import Langlands.GroupScheme.RelativeLevi.ParabolicMaximalTori

/-! # A common maximal torus and the signed partition of absolute roots -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u

/-- A maximal torus in a twisted Levi is maximal in the ambient group via the given inclusion. -/
theorem IsTwistedLevi.maximalTorus {F : Type u} [Field F]
    {M G : GroupScheme (Spec (CommRingCat.of F))} {i : M ⟶ G} (hi : IsTwistedLevi i)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {j : S.toGrp ⟶ M}
    (hj : IsMaximalTorus j) : IsMaximalTorus (j ≫ i) := by
  let := hi.levi.smooth
  let := hi.levi.isAffineHom
  let := hi.ambient.smooth
  let := hi.ambient.isAffineHom
  obtain ⟨E, _, _, P, p, l, hp, hl, he⟩ := hi.geometric
  have hjE := (maximalTorusBaseChange F E M S j hj.1 hj.2.1).mp hj
  apply (maximalTorusBaseChange F E G S (j ≫ i) hj.1 (hj.2.1.comp hi.closed)).mpr
  let := hl.isAffineHom
  let := hl.isConnectedReductive.smooth
  obtain ⟨U, r, hr, hmul⟩ := hl.exists_unipotentRadical
  have hP := hjE.comp_of_radical_complement l r hl.isClosedSubgroup hr.1
  change IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F E)).obj S)
    ((GroupScheme.baseChange (algebraBaseMap F E)).map (j ≫ i))
  rw [Functor.map_comp, ← he, ← Category.assoc]
  exact hP.comp_parabolic p hp (hi.ambient.baseChange_fieldPoint (algebraBaseMap F E))

/-- The internal and complementary roots give the ordered signed partition on the common torus. -/
theorem leviRootPartition : LeviRootPartitionStatement.{u} := by
  intro F K _ _ _ M G i hi S j hj
  let := hi.levi.isAffineHom
  let := hi.ambient.isAffineHom
  have hji := hi.maximalTorus hj
  refine ⟨hji, fun hS => ?_⟩
  have hsub : rootFinset K j ⊆ rootFinset K (j ≫ i) := by
    intro α hα
    rw [mem_rootFinset (roots_baseChange_finite hi.levi j hS)] at hα
    rw [mem_rootFinset (roots_baseChange_finite hi.ambient (j ≫ i) hS), rootSet,
      Functor.map_comp]
    let B := GroupScheme.baseChange (algebraBaseMap F K)
    let : IsAffineHom (B.obj M).X.hom :=
      (hi.levi.baseChange_fieldPoint (algebraBaseMap F K)).isAffineHom
    let : IsAffineHom (B.obj G).X.hom :=
      (hi.ambient.baseChange_fieldPoint (algebraBaseMap F K)).isAffineHom
    let : Mono (B.map i).hom.hom := (hi.closed.baseChange (algebraBaseMap F K)).mono_overHom
    exact roots_subset_comp (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S)
      (B.map i) (B.map j) hα
  have hM := rootFinset_isGaloisRootSet hi.levi hj hS
  have hG := rootFinset_isGaloisRootSet hi.ambient hji hS
  have hC := isGaloisRootSet_sdiff hG hM.galois_mem hM.neg_mem
  let e := (Equiv.Finset.union (rootFinset K j) (leviComplement K i j)
    Finset.disjoint_sdiff).trans (Finset.equivOfEq (Finset.union_sdiff_of_subset hsub))
  exact ⟨hsub, hC, e, fun _ _ => Subtype.ext rfl, fun _ _ => Subtype.ext rfl,
    fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl, fun _ => rfl, fun _ => rfl⟩

end Langlands.Endoscopy.Cover
