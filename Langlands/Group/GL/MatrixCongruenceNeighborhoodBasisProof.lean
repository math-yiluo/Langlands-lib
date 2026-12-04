import Langlands.Group.GL.MatrixCongruenceNeighborhoodBasisStatement
import Langlands.GroupScheme.IntegralModel.StandardCongruenceMatrixEntryProof
import Langlands.GroupScheme.IntegralModel.CongruenceNeighborhoodBasisProof
import Langlands.Group.GL.AlgebraicPointTopology

/-! # The matrix congruence neighborhood basis -/

open CategoryTheory AlgebraicGeometry Topology
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

universe u

namespace Langlands.GeneralLinear

/-- The literal matrix sets are compact open subgroups forming a basis at one. -/
theorem matrixCongruenceNeighborhoodBasis : MatrixCongruenceNeighborhoodBasisStatement.{u} := by
  intro F _ _ _ _ n K
  let G := GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
  have := GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
  let M := GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin n)
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let e : rationalPoints G ≃ₜ* Langlands.GeneralLinear n F :=
    GeneralLinear.rationalPointsContinuousMulEquiv n F
  have hImage (r : ℕ+) : e '' (M.congruenceSubgroupAt r : Set (rationalPoints G)) = K r := by
    ext A
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (GeneralLinear.standardCongruenceMatrixEntry ↥𝒪[F] F n r g).mp hg
    · intro hA
      refine ⟨e.symm A, ?_, e.apply_symm_apply A⟩
      apply (GeneralLinear.standardCongruenceMatrixEntry ↥𝒪[F] F n r (e.symm A)).mpr
      change e (e.symm A) ∈ K r
      rwa [e.apply_symm_apply]
  have hTower := LocalFieldIntegralModel.congruenceNeighborhoodBasis_proof F G M
  have hLevels (r : ℕ+) : IsCompact (K r) ∧ IsOpen (K r) := by
    rw [← hImage r]
    exact ⟨(hTower.2.2.1 r).1.image e.continuous,
      e.toHomeomorph.isOpenMap _ (hTower.2.2.1 r).2.1⟩
  refine ⟨fun r => ⟨(M.congruenceSubgroupAt r).map e.toMonoidHom, hImage r, hLevels r⟩, ?_⟩
  apply Filter.hasBasis_iff.mpr
  intro U
  constructor
  · intro hU
    have hPreimage : e ⁻¹' U ∈ 𝓝 (1 : rationalPoints G) := by
      apply e.continuous.continuousAt.preimage_mem_nhds
      change U ∈ 𝓝 (e 1)
      simpa only [map_one] using hU
    obtain ⟨r, hr⟩ := hTower.2.2.2 _ hPreimage
    refine ⟨r, trivial, ?_⟩
    rw [← hImage r]
    exact Set.image_subset_iff.mpr hr
  · rintro ⟨r, -, hr⟩
    have hOne : (1 : Langlands.GeneralLinear n F) ∈ K r := by
      rw [← hImage r]
      exact ⟨1, Subgroup.one_mem _, map_one e⟩
    exact Filter.mem_of_superset ((hLevels r).2.mem_nhds hOne) hr

end Langlands.GeneralLinear
