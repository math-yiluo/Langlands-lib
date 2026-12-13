import Langlands.BaseChange.Unitary.SimpleRootBallIntegralPairs
import Langlands.GroupScheme.IntegralModel.OrderedCellLemmas
import Langlands.GroupScheme.Dynamic.PresentationComparison

/-! # The congruence kernel lies in the integral opposite cell -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Building Langlands.LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

open RelativeRoot

open Langlands.AlgebraicGeometry.PointTopology

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Smooth M.model.group.X.hom := M.model_reductive.smooth

open IntegralModel IntegralModel.DynamicModels

set_option quotPrecheck false in
local notation "bK" => Spec.algebraMap ↥𝒪[k] k

private theorem three_factors {V Z U : FieldGroup k}
    {iV : V ⟶ M.group} {iZ : Z ⟶ M.group} {iU : U ⟶ M.group}
    (c : IntegralTripleCellData M.model V Z U iV iZ iU)
    {x : rationalPoints M.group} (hx : x ∈ M.model.congruenceSubgroup) :
    ∃ (v z u : rationalPoints M.group), v ∈ (rationalPoints.map iV).range ∧
      z ∈ (rationalPoints.map iZ).range ∧ u ∈ (rationalPoints.map iU).range ∧
      v ∈ M.model.integralPoints ∧ z ∈ M.model.integralPoints ∧ u ∈ M.model.integralPoints ∧
      x = v * z * u := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [← IntegralModel.congruenceKernelAt_one] at hy
  obtain ⟨t, ht⟩ := (c.congruenceProductEquiv 1).surjective ⟨y, hy⟩
  have he := congrArg Subtype.val ht
  rw [IntegralTripleCellData.congruenceProductEquiv_val] at he
  refine ⟨_, _, _, ⟨c.negative.integralPointMap t.1.val, rfl⟩,
    ⟨c.middle.integralPointMap t.2.1.val, rfl⟩, ⟨c.positive.integralPointMap t.2.2.val, rfl⟩,
    ⟨_, c.negativeMap.integralPointMap_naturality _⟩,
    ⟨_, c.middleMap.integralPointMap_naturality _⟩,
    ⟨_, c.positiveMap.integralPointMap_naturality _⟩, ?_⟩
  change _ = y at he
  rw [← he, map_mul, map_mul, c.negativeMap.integralPointMap_naturality,
    c.middleMap.integralPointMap_naturality, c.positiveMap.integralPointMap_naturality]

namespace Extension

variable {D} (E : Extension D) (ν : cocharacterLattice D.split)

abbrev action : (Gm (Spec (CommRingCat.of ↥𝒪[k]))).toGrp ⟶ M.model.group :=
  CommGroupScheme.groupHom (E.cochar ν) ≫ E.j

theorem action_neg : E.action (-ν) = Dynamic.oppositeCocharacter (E.action ν) := by
  unfold action
  rw [map_neg, groupHom_neg_comp_eq_oppositeCocharacter_overBase]

theorem action_generic :
    Dynamic.baseChangeCocharacter bK (E.action ν) ≫ M.model.genericIso.hom =
    CommGroupScheme.groupHom ν ≫ D.splitInclusion := by
  unfold action
  rw [Dynamic.baseChangeCocharacter_comp_hom, Category.assoc]
  exact E.generic_cochar ν

theorem action_generic_inv :
    (CommGroupScheme.groupHom ν ≫ D.splitInclusion) ≫ M.model.genericIso.inv =
      Dynamic.baseChangeCocharacter bK (E.action ν) := by
  rw [← E.action_generic, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private local instance : IsAffine M.model.group.X.left := isAffine_of_isAffineHom M.model.group.X.hom

theorem unipotent_rep :
    (Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      (M.model.genericHom (Dynamic.Affine.unipotentHom (E.action ν))) := by
  rw [Dynamic.unipotent_eq_comap_of_iso _ M.model.genericIso.symm, Iso.symm_hom, E.action_generic_inv]
  exact unipotent_isRepresentedBy_genericHom M.model (E.action ν)

theorem centralizer_rep :
    (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      (M.model.genericHom (Dynamic.Affine.centralizerHom (E.action ν))) := by
  rw [Dynamic.centralizer_eq_comap_of_iso _ M.model.genericIso.symm, Iso.symm_hom, E.action_generic_inv]
  have h := (Dynamic.Affine.isRepresentedBy_centralizerHom (E.action ν)).baseChange bK
  rw [← Dynamic.centralizer_baseChange] at h
  exact h.comp_iso M.model.genericIso

include E in
theorem cell (hν : IsGenericCocharacter D.splitInclusion ν)
    (hP : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      M.borelMap) (g : G) (hg : g ∈ levelOne M) :
    ∃ (q : B.borel.P) (w : G), (q : G) ∈ B.level.subgroup ∧ w ∈ B.opposite ∧
      w ∈ B.level.subgroup ∧ g = (q : G) * w := by
  obtain ⟨x, hx, rfl⟩ := hg
  obtain ⟨v, z, u, hv, hz, hu, hvk, hzk, huk, he⟩ :=
    three_factors (M := M) (tripleCell M.model (E.action ν)) (M.model.congruenceSubgroup.inv_mem hx)
  have hv' : M.points v ∈ B.opposite := by
    rw [← negative_map D ν hν hP]
    refine ⟨v, ?_, rfl⟩
    unfold contracting
    rw [← (E.unipotent_rep (-ν)).2, E.action_neg]
    exact hv
  have hz' : z ∈ (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).carrier
      (Over.mk (𝟙 _)) := by rw [← (E.centralizer_rep ν).2]; exact hz
  have hu' : u ∈ contracting D ν := by unfold contracting; rw [← (E.unipotent_rep ν).2]; exact hu
  have hzu : M.points (z * u) ∈ B.borel.P := by
    rw [← M.borel_eq]
    refine ⟨z * u, ?_, rfl⟩
    change z * u ∈ (SubgroupFunctor.range M.borelMap).carrier (Over.mk (𝟙 _))
    rw [hP.2]
    exact Subgroup.mul_mem _ (Dynamic.centralizer_le_parabolic _ _ hz')
      (Dynamic.unipotent_le_parabolic _ _ hu')
  refine ⟨⟨_, B.borel.P.inv_mem hzu⟩, (M.points v)⁻¹,
    B.level.subgroup.inv_mem ((mem_level M _).mpr (M.model.integralPoints.mul_mem hzk huk)),
    B.opposite.inv_mem hv', B.level.subgroup.inv_mem ((mem_level M _).mpr hvk), ?_⟩
  change M.points x = (M.points (z * u))⁻¹ * (M.points v)⁻¹
  rw [← map_inv, ← map_inv, ← map_mul, ← mul_inv_rev, ← mul_assoc, ← he, inv_inv]

end Extension

end Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall
