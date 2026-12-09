import Langlands.GroupScheme.IntegralModel.CongruenceLieUnramified
import Langlands.GroupScheme.IntegralModel.LieLatticeDescent
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction
import Langlands.GroupScheme.IntegralModel.SemilinearExtension

/-! # Integral point, congruence and Lie transport along coefficient isomorphisms -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

open GaloisPointComparison

variable {R A k K : Type u} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
  [Field k] [Field K] [Algebra R k] [Algebra A K] [IsFractionRing R k] [IsFractionRing A K]
  [Algebra R A] [Algebra k K] [Algebra R K] [IsScalarTower R A K] [IsScalarTower R k K]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (M : IntegralModel R k G)

/-- Every section of the scalar-extended model comes from an original section
if the coefficient map is bijective. -/
theorem integralPoints_baseChange_eq_map_of_bijective
    (hA : Function.Bijective (algebraMap R A)) :
    (M.baseChange A K).integralPoints = M.integralPoints.map (rationalExtend k K G) := by
  have : IsIso (Spec.algebraMap R A) := isIso_SpecMap_iff.mpr hA
  ext g
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨x, rfl⟩ := (baseChangeSectionHom_bijective_of_isIso (Spec.algebraMap R A) M.group).2 s
    exact ⟨M.integralPointMap x, ⟨x, rfl⟩, by
      rw [M.baseChange_integralPointMap A K, rationalExtend_hom_eq_baseChangeSectionHom]⟩
  · rintro ⟨x, hx, rfl⟩
    rw [rationalExtend_hom_eq_baseChangeSectionHom]
    exact M.baseChange_map_mem_integralPoints A K hx

variable [IsLocalRing R] [IsLocalRing A] [IsLocalHom (algebraMap R A)]
  {H : GroupScheme (Spec (CommRingCat.of K))}
  (N : IntegralModel A K H) (j : baseChanged k K G ⟶ H)

/-- If the generic map preserves integral points and the source model is smooth,
it preserves congruence to the unit after an isomorphism of coefficient rings. -/
theorem map_congruenceSubgroupAt_le_of_coefficientIso
    (hA : Function.Bijective (algebraMap R A))
    (hext : HasSmoothHomExtension (R := A) (L := K)) (hM : M.IsSmooth)
    (hMN : M.integralPoints.map ((rationalPoints.map j).comp (rationalExtend k K G)) ≤
      N.integralPoints) (n : ℕ+) :
    (M.congruenceSubgroupAt n).map ((rationalPoints.map j).comp (rationalExtend k K G)) ≤
      N.congruenceSubgroupAt n := by
  obtain ⟨φ⟩ := hext _ _ j (M.baseChange A K) N (M.isSmooth_baseChange A K hM) (by
    intro x hx
    rw [M.integralPoints_baseChange_eq_map_of_bijective hA] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hMN ⟨y, hy, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩
  exact φ.map_mem_congruenceSubgroupAt n (M.congruenceSubgroupExtend A K n ⟨x, hx⟩).property

omit [IsLocalRing R] [IsLocalRing A] [IsLocalHom (algebraMap R A)] in
/-- A generic isomorphism identifying integral points of smooth models across
isomorphic coefficients preserves and reflects membership in the Lie lattices. -/
theorem map_baseChangeMap_mem_lieLattice_iff_of_coefficientIso
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (θ : baseChanged k K G ≅ H)
    (hA : Function.Bijective (algebraMap R A))
    (hext : HasSmoothHomExtension (R := A) (L := K)) (hM : M.IsSmooth) (hN : N.IsSmooth)
    (hMN : M.integralPoints.map ((rationalPoints.map θ.hom).comp (rationalExtend k K G)) =
      N.integralPoints) (X : GenericLie R G) :
    GenericLie.map A θ.hom (GenericLie.baseChangeMap R A K G X) ∈ N.lieLattice ↔
      X ∈ M.lieLattice := by
  have hPoints : (M.baseChange A K).integralPoints.map (rationalPoints.map θ.hom) =
      N.integralPoints := by
    rw [M.integralPoints_baseChange_eq_map_of_bijective hA, Subgroup.map_map]
    exact hMN
  obtain ⟨φ⟩ := hext _ _ θ.hom (M.baseChange A K) N (M.isSmooth_baseChange A K hM) fun x hx =>
    hPoints ▸ (show rationalPoints.map θ.hom x ∈
      (M.baseChange A K).integralPoints.map (rationalPoints.map θ.hom) from ⟨x, hx, rfl⟩)
  obtain ⟨ψ⟩ := hext _ _ θ.inv N (M.baseChange A K) hN fun x hx => by
    rw [← hPoints] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have h : rationalPoints.map θ.inv (rationalPoints.map θ.hom y) = y := by
      change (y ≫ θ.hom.hom.hom) ≫ θ.inv.hom.hom = y
      simp only [Category.assoc, ← Grp.comp_hom_hom, θ.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
    rwa [h]
  have hintersection (x : k) (hx : algebraMap k K x ∈ Set.range (algebraMap A K)) :
      x ∈ Set.range (algebraMap R k) := by
    obtain ⟨a, ha⟩ := hx
    obtain ⟨r, rfl⟩ := hA.surjective a
    refine ⟨r, (algebraMap k K).injective ?_⟩
    simpa only [← IsScalarTower.algebraMap_apply] using ha
  constructor
  · intro hx
    have hy := ψ.map_lieLattice_le (Submodule.mem_map_of_mem hx)
    rw [← GenericLie.map_comp, θ.hom_inv_id, GenericLie.map_id] at hy
    exact M.mem_lieLattice_of_baseChangeMap_mem A K hintersection hy
  · intro hx
    exact φ.map_lieLattice_le (Submodule.mem_map_of_mem (M.baseChangeMap_mem_lieLattice A K hx))

end Langlands.GroupScheme.IntegralModel
