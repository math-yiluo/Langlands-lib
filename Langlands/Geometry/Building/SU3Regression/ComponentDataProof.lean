import Langlands.Geometry.Building.SU3Regression.ComponentData
import Langlands.BruhatTits.IntegralModels.SimplyConnectedZeroPoints
import Langlands.Geometry.Building.PointwiseFacetStabilizers
import Langlands.Geometry.Building.AffineWeylFacetFixing
import Langlands.Geometry.Building.ZeroSubgroupCommutatorNormality
import Langlands.Geometry.Building.SimplyConnectedChamberNormalizer

/-!
# The quasi-split `SU_3`: no component and no length-zero data (proof)

This module proves `SU3ComponentDataStatement` as `su3ComponentData`. Only simple
connectedness of `G = HermitianRoot.SchemeModel.groupScheme F E H w hw`
(`HermitianRoot.SchemeModel.isSimplyConnected`) and the group axioms of the datum are used:

* `G(F)^0 = G(F)`: the image `G(F)^♮` of the simply connected cover is all of `G(F)`
  (`simplyConnectedImage_eq_top_of_isSimplyConnected`), and `G(F)^♮ ≤ G(F)^0`;
* `G(F)^1 = G(F)`: a semisimple group has no nontrivial rational character
  (`rationalCharacters_subsingleton_of_isSemisimple`);
* parahorics: Axiom 4.1.20 (`neutral_points`) makes `D.parahoric x` the pointwise fixer of `x`
  inside `G(F)^0 = G(F)`, and an element of `G(F)^0` preserving a building facet fixes it
  pointwise (`ParahoricBuildingData.facetZeroStabilizer_smul_eq`);
* `Z(F)^0` is normal in `N(F)` (`ParahoricBuildingData.normal_normalizerZero`), the affine part
  `(N(F) ∩ G(F)^0)/Z(F)^0` is everything because `G(F)^0 = G(F)`, and a chamber-preserving
  element of `N(F)` lies in `Z(F)^0`
  (`ParahoricBuildingData.mem_normalizerZero_of_stabilizes_chamber_of_isSimplyConnected`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Pointwise CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

/-- **No component or length-zero data for `SU_3`** (`SU3ComponentDataStatement`). -/
theorem su3ComponentData : SU3ComponentDataStatement.{u} := by
  intro F _ _ _ _ E _ _ _ _ H w hw D hD
  have hG : IsSimplyConnected (HermitianRoot.SchemeModel.groupScheme F E H w hw) :=
    HermitianRoot.SchemeModel.isSimplyConnected F E H w hw
  -- `G(F)^♮ = G(F)`, and `G(F)^♮ ≤ G(F)^0`.
  have hzero : D.base.zeroSubgroup = ⊤ := by
    have h := Langlands.BruhatTits.IntegralModels.simplyConnectedImage_eq_top_of_isSimplyConnected
      D.base.zeroDatum.isSimplyConnectedDerivedCover hG
    rw [eq_top_iff]
    exact le_trans (le_of_eq h.symm) D.base.zeroDatum.simplyConnectedImage_le_zeroSubgroup
  have hA := hD.affineRootSystem.apartmentAxioms
  refine ⟨hzero, ?_, ?_, ?_⟩
  · -- `G(F)^1 = G(F)`: the only rational character is trivial.
    have hchar := rationalCharacters_subsingleton_of_isSemisimple hG.isSemisimple
    rw [eq_top_iff]
    intro g _
    rw [Plancherel.mem_rationalCommonNormKernel]
    intro χ
    rw [Subsingleton.elim χ 0, rationalCharacterEval_zero, map_one]
  · intro x
    -- Axiom 4.1.20: the parahoric is the pointwise fixer inside `G(F)^0 = G(F)`.
    have hpar : D.parahoric x = D.base.pointwiseFixer x.val := by
      have h : D.parahoric x = D.base.pointwiseFixer x.val ⊓ D.base.zeroSubgroup :=
        hD.bruhatTitsGroupSchemes.neutral_points (BuildingModelIndex.ofFacet x)
      rw [h, hzero, inf_top_eq]
    refine ⟨hpar, ?_⟩
    rw [hpar]
    -- A Tits system at a chamber of the apartment, from Axiom 4.1.9.
    have hΨ := hA.isAffineRootSystem_affineRoots.isLocallyFiniteReflectionArrangement
    obtain ⟨p, hp, -⟩ := hΨ.exists_regularPoint_closure (Classical.arbitrary D.base.Apartment)
    obtain ⟨W, instW, π, Sgen, hT⟩ := hD.titsSystem _ ⟨p, hp, rfl⟩
    ext g
    constructor
    · intro hg
      rw [MulAction.mem_stabilizer_iff]
      ext y
      rw [Set.mem_smul_set]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz' : g • z = z := hg ⟨z, hz⟩
        rwa [hz']
      · intro hy
        exact ⟨y, hy, hg ⟨y, hy⟩⟩
    · intro hg
      rintro ⟨y, hy⟩
      have hg0 : g ∈ D.base.zeroSubgroup := hzero ▸ Subgroup.mem_top g
      exact D.base.facetZeroStabilizer_smul_eq hA hD.building.normalizerApartmentStabilizer
        hD.affineRootSystem.compatibleApartmentFacets hT x ⟨g, hg0⟩ hg hy
  · have := D.base.normal_normalizerZero
    refine ⟨D.base.normal_normalizerZero, ?_, ?_⟩
    · -- `N(F) ∩ G(F)^0 = N(F)`.
      rw [eq_top_iff]
      rintro q -
      obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective D.base.normalizerZero q
      refine ⟨n, ?_, rfl⟩
      change (n : rationalPoints _) ∈ D.base.zeroSubgroup
      rw [hzero]
      exact Subgroup.mem_top _
    · -- A chamber-preserving element of `N(F) = N(F) ∩ G(F)^0` lies in `Z(F)^0`.
      intro C hC
      rw [eq_bot_iff]
      rintro _ ⟨n, hnC, rfl⟩
      rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      refine D.base.mem_normalizerZero_of_stabilizes_chamber_of_isSimplyConnected hA hG hC n
        ?_ hnC
      change (n : rationalPoints _) ∈ D.base.zeroSubgroup
      rw [hzero]
      exact Subgroup.mem_top _

end Langlands.Geometry.Building
