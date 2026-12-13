import Langlands.BaseChange.Unitary.RationalBorelOppositeDynamics
import Langlands.BaseChange.Unitary.UnramifiedRootModuli
import Langlands.BruhatTits.Unipotent.CompactOpenContainmentProof
import Langlands.BruhatTits.Unipotent.JacquetCompactContainmentProof

/-! # Unimodularity of the closed subgroups of the rational Borel radical -/

noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel

universe u

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

include D in
theorem radical_unimodular [NonarchimedeanGroup G] [LocallyCompactSpace G]
    {V : Subgroup G} (hV : IsClosed (V : Set G)) (hv : V ≤ B.borel.U) :
    Aubert.General.IsUnimodularModulus V hV := by
  apply Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups
  let : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  let : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let : TopologicalSpace (rationalPoints M.group) := rationalPointTopology k M.group.X
  obtain ⟨ν, _, hP⟩ := D.exists_borelCocharacter
  let χ := CommGroupScheme.groupHom ν ≫ D.splitInclusion
  let U := (Dynamic.unipotent χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  have he : U.map M.points.toMonoidHom = B.borel.U := by
    dsimp only [U, χ]
    rw [← (D.represents_unipotent ν hP).2]
    exact M.radical_eq
  have hmem (x : V) : M.points.symm x ∈ U := by
    have hx := hv x.property
    rw [← he] at hx
    obtain ⟨y, hy, hy'⟩ := hx
    change M.points y = (x : G) at hy'
    rwa [← hy', M.points.symm_apply_apply]
  let F : V → U := fun x => ⟨_, hmem x⟩
  have hsymm : Continuous M.points.symm := by
    rw [M.topology.isEmbedding.continuous_iff]
    simp only [Function.comp_def, MulEquiv.apply_symm_apply]
    exact continuous_id
  have hF : Continuous F := (hsymm.comp continuous_subtype_val).subtype_mk hmem
  intro C hC
  obtain ⟨K, hK, hCK⟩ := BruhatTits.dynamicUnipotent_isLimitOfCompactSubgroups
    BruhatTits.dynamicUnipotentCompactOpenContainment k M.group M.reductive χ _ (hC.image hF)
  let f := M.points.toMonoidHom.comp U.subtype
  refine ⟨(K.map f).comap V.subtype, ?_, ?_⟩
  · have hf : Continuous f := M.topology.continuous.comp continuous_subtype_val
    exact (IsClosedEmbedding.subtypeVal hV).isCompact_preimage (hK.image hf)
  · intro x hx
    exact ⟨F x, hCK ⟨x, hx, rfl⟩, M.points.apply_symm_apply x⟩

include D in
theorem normalizes_opposite : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G) := by
  let : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  obtain ⟨ν, hν, hP⟩ := D.exists_borelCocharacter
  have hU := D.represents_opposite_unipotent ν hν hP
  rw [← groupHom_neg_comp_eq_oppositeCocharacter] at hU
  have hQ := D.represents_opposite_parabolic ν hν hP
  let χ := CommGroupScheme.groupHom (-ν) ≫ D.splitInclusion
  let X := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  have hop : ((Dynamic.unipotent χ).carrier X).map M.points.toMonoidHom = B.opposite := by
    dsimp only [χ]
    rw [← hU.2]
    exact D.opposite_eq
  have hc : ∀ m ∈ B.borel.M, ∀ x ∈ B.opposite, m * x * m⁻¹ ∈ B.opposite := by
    rw [← M.torus_eq, ← D.torus_eq, ← hop]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ _ ⟨x, hx, rfl⟩
    let y := rationalPoints.map (D.torusToOpposite ≫ D.oppositeMap) t
    have hy : y ∈ (Dynamic.parabolic χ).carrier X := by
      dsimp only [χ]
      rw [← hQ.2]
      refine ⟨rationalPoints.map D.torusToOpposite t, ?_⟩
      change (t ≫ D.torusToOpposite.hom.hom) ≫ D.oppositeMap.hom.hom =
        t ≫ (D.torusToOpposite ≫ D.oppositeMap).hom.hom
      simp only [Grp.comp_hom_hom, Category.assoc]
    exact ⟨_, Dynamic.conj_mem_unipotent χ hy hx, by simp only [map_mul, map_inv]; rfl⟩
  intro m hm x
  refine ⟨hc m hm x, fun hx => ?_⟩
  simpa [mul_assoc] using hc _ (B.borel.M.inv_mem hm) _ hx

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel
