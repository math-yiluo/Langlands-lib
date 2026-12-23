import Langlands.GroupScheme.IntegralModel.TorusModelGenericSplitting
import Langlands.GroupScheme.Torus.UniversalAdjointCoefficients
import Langlands.Algebra.InternalSumProjection

/-!
# Weight projections preserve the Lie lattice of a model with a split integral torus

Let `N` be a smooth integral model over a domain `A` with fraction field `L` of an affine group
`H` over `L`, and let `i` be a split torus of `N` over `A`. If the generic fibre of `i` is, up to
an isomorphism of split tori, a torus `j : T ⟶ H`, then the projection of `Lie(H)` onto each
weight space of `j` maps the Lie lattice of `N` into itself.
-/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.IntegralModel

variable {A L : Type u} [CommRing A] [IsDomain A] [Field L] [Algebra A L] [IsFractionRing A L]
  {H : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  (N : IntegralModel A L H) {I : Type u} [Fintype I] [DecidableEq I]

open Classical in
/-- **Weight projections preserve the Lie lattice.** Let `i` be a split torus of the smooth
model `N` whose generic fibre is `e⁻¹ ≫ j` for a split torus `j : T ⟶ H` and an isomorphism
`e` of `T` with the coordinate split torus. Then the projection of `Lie(H)` onto the weight
space of `j` for any character `χ`, along the other weight spaces, maps the Lie lattice of `N`
into itself. -/
theorem projection_weightSpace_mem_lieLattice [Smooth N.group.X.hom]
    (i : splitTorus (Spec (CommRingCat.of A)) I ⟶ N.group)
    {T : CommGroupScheme (Spec (CommRingCat.of L))} (hT : IsSplitTorus T.toGrp)
    (j : T.toGrp ⟶ H)
    (e : T.toGrp ≅ (splitTorus.commGroupScheme (Spec (CommRingCat.of L)) I).toGrp)
    (he : N.genericSplitTorusHom i = e.inv ≫ j) (χ : characterLattice T)
    {Y : GenericLie A H} (hY : Y ∈ N.lieLattice) :
    (GenericLie.equiv A H).symm (InternalSum.projection
      (isInternal_weightSpace_of_isSplitTorus L H T hT j) χ (GenericLie.equiv A H Y)) ∈
        N.lieLattice := by
  obtain ⟨X, rfl⟩ := hY
  have hterm (m : I → ℤ) : GenericLie.equiv A H
      (N.lieMap (splitTorus.universalAdjointCoefficients I N.group i X m)) ∈
        weightSpace j (characterLattice.comapIso e
          (splitTorus.exponentCharacter (Spec (CommRingCat.of L)) I m)) := by
    rw [weightSpace_comapIso, ← he]
    exact lieMap_mem_weightSpace_genericSplitTorusHom N i m
      (splitTorus.universalAdjointCoefficients_mem_exponentWeightSpace I N.group i X m)
  have hsum : N.lieMap X = ∑ m ∈ (splitTorus.universalAdjointCoefficients I N.group i X).support,
      N.lieMap (splitTorus.universalAdjointCoefficients I N.group i X m) := by
    conv_lhs => rw [← splitTorus.universalAdjointCoefficients_sum I N.group i X]
    rw [Finsupp.sum, map_sum]
  rw [hsum, map_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases hm : characterLattice.comapIso e
      (splitTorus.exponentCharacter (Spec (CommRingCat.of L)) I m) = χ
  · subst hm
    rw [InternalSum.projection_of_mem _ (hterm m), LinearEquiv.symm_apply_apply]
    exact ⟨_, rfl⟩
  · rw [InternalSum.projection_of_mem_ne _ hm (hterm m), map_zero]
    exact Submodule.zero_mem _

end Langlands.GroupScheme.IntegralModel
