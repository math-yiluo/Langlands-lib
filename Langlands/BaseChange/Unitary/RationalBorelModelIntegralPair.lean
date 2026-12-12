import Langlands.AlgebraicGeometry.DvrSmoothFibers
import Langlands.BaseChange.Unitary.SimilitudeAdjointTwistProof
import Langlands.GroupScheme.Reductive.TorusFibreMaximality
import Langlands.GroupScheme.RelativeLevi.BorelFiberTransport
import Langlands.GroupScheme.Torus.FieldPointMaximality

/-! # The integral Borel pair in a rational Borel model -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.AlgebraicGeometry Langlands.GroupScheme
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
  {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  (M : RationalBorelModel k B)

private theorem genericBorel :
    IsGeometricBorelSubgroup
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[k] k)).map M.integralBorelMap.hom) := by
  have h := (M.isBorelPair.1.iso_comp M.integralBorel.genericIso).comp_iso
    M.model.genericIso.symm
  change IsGeometricBorelSubgroup
    ((M.integralBorel.genericIso.hom ≫ M.borelMap) ≫ M.model.genericIso.inv) at h
  simpa only [← M.integralBorelMap.generic_comm, Category.assoc, Iso.hom_inv_id,
    Category.comp_id] using h

private theorem genericMaximalTorus :
    IsMaximalTorus
      (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[k] k)).obj M.integralTorus)
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[k] k)).map
        (M.integralTorusToBorel ≫ M.integralBorelMap.hom)) := by
  have h := (IsMaximalTorus.iso_comp
    (T' := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[k] k)).obj M.integralTorus)
    M.torusModel.genericIso M.isBorelPair.2).comp_iso M.model.genericIso.symm
  change IsMaximalTorus
    (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[k] k)).obj M.integralTorus)
    ((M.torusModel.genericIso.hom ≫
    M.torusToBorel ≫ M.borelMap) ≫ M.model.genericIso.inv) at h
  rw [← M.torusModelHom.generic_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  exact h

private theorem residuePair_of_coefficientIso
    (s : Spec (CommRingCat.of ↥𝒪[k])) {K : Type u} [Field K]
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of ↥𝒪[k]))
    (e : Spec (CommRingCat.of K) ≅ Spec ((Spec (CommRingCat.of ↥𝒪[k])).residueField s))
    (he : e.hom ≫ (Spec (CommRingCat.of ↥𝒪[k])).fromSpecResidueField s = b)
    (hb : IsGeometricBorelSubgroup ((GroupScheme.baseChange b).map M.integralBorelMap.hom))
    (ht : IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj M.integralTorus)
      ((GroupScheme.baseChange b).map (M.integralTorusToBorel ≫ M.integralBorelMap.hom))) :
    IsGeometricBorelSubgroup (RelativeLevi.residueFiberHom M.integralBorelMap.hom s) ∧
      IsMaximalTorus
        (T := (CommGroupScheme.baseChange
          ((Spec (CommRingCat.of ↥𝒪[k])).fromSpecResidueField s)).obj M.integralTorus)
        (RelativeLevi.residueFiberHom (M.integralTorusToBorel ≫ M.integralBorelMap.hom) s) := by
  let a := (Spec (CommRingCat.of ↥𝒪[k])).fromSpecResidueField s
  let φ : (Spec (CommRingCat.of ↥𝒪[k])).residueField s ⟶ CommRingCat.of K :=
    Spec.preimage e.hom
  let algebra : Algebra ((Spec (CommRingCat.of ↥𝒪[k])).residueField s) K := φ.hom.toAlgebra
  have hφ : Spec.map φ ≫ a = b := by
    rw [Spec.map_preimage]
    exact he
  let affine : IsAffineHom ((GroupScheme.baseChange a).obj M.model.group).X.hom :=
    (M.model_reductive.isConnectedReductive_residueFiber s).isAffineHom
  constructor
  · exact @IsGeometricBorelSubgroup.of_baseChange_field _ K _ _ algebra _ _ _ affine
      ((isGeometricBorelSubgroup_pullbackComparison_iff
        (i := M.integralBorelMap.hom) a (Spec.map φ) b hφ).mpr hb)
      (M.integralBorel_closed.baseChange a)
  · exact @IsMaximalTorus.of_baseChange _ K _ _ algebra _ _ _
      (M.integralTorus_closed.baseChange a)
      (isMaximalTorus_baseChange_comp a (Spec.map φ) M.integralTorus
        (M.integralTorusToBorel ≫ M.integralBorelMap.hom) (hφ.symm ▸ ht))

/-- The two prescribed fibres of a rational Borel model give a relative Borel and
a fibrewise maximal torus over its valuation ring. -/
theorem integralBorelPair :
    IsRelativeBorelSubgroup M.integralBorelMap.hom ∧
      IsFibrewiseMaximalTorus (T := M.integralTorus)
        (M.integralTorusToBorel ≫ M.integralBorelMap.hom) := by
  have hFibres (s : Spec (CommRingCat.of ↥𝒪[k])) :
      IsGeometricBorelSubgroup (RelativeLevi.residueFiberHom M.integralBorelMap.hom s) ∧
        IsMaximalTorus
          (T := (CommGroupScheme.baseChange
            ((Spec (CommRingCat.of ↥𝒪[k])).fromSpecResidueField s)).obj M.integralTorus)
          (RelativeLevi.residueFiberHom (M.integralTorusToBorel ≫ M.integralBorelMap.hom) s) := by
    rcases FlatReducedDvrConnectedness.point_eq_generic_or_closed ↥𝒪[k] s with hs | hs
    · have h : s = genericPoint (Spec (CommRingCat.of ↥𝒪[k])) := by
        rw [genericPoint_eq_bot_of_affine]
        exact hs
      rw [h]
      exact M.residuePair_of_coefficientIso _ (Spec.algebraMap ↥𝒪[k] k)
        (fractionFieldGenericPointIso (CommRingCat.of ↥𝒪[k]) k)
        (fractionFieldGenericPointIso_hom_fromSpecResidueField (CommRingCat.of ↥𝒪[k]) k)
        M.genericBorel M.genericMaximalTorus
    · subst s
      exact M.residuePair_of_coefficientIso _ (IntegralModel.residueBaseMap ↥𝒪[k])
        (closedPointResidueSpecIso ↥𝒪[k])
        (closedPointResidueSpecIso_hom_fromSpecResidueField ↥𝒪[k])
        M.specialFibre_borelPair.1 M.specialFibre_borelPair.2
  refine ⟨⟨⟨?_, inferInstance, ?_, fun s => (hFibres s).1.isParabolicSubgroup⟩,
    fun s => (hFibres s).1⟩, fun s => (hFibres s).2⟩
  · let : Smooth (pullback.snd M.integralBorel.group.X.hom (Spec.algebraMap ↥𝒪[k] k)) :=
      M.genericBorel.1.smooth
    let : Smooth (pullback.snd M.integralBorel.group.X.hom (Spec.algebraMap ↥𝒪[k]
        (IsLocalRing.ResidueField ↥𝒪[k]))) := by
      rw [show Spec.algebraMap ↥𝒪[k] (IsLocalRing.ResidueField ↥𝒪[k]) =
          IntegralModel.residueBaseMap ↥𝒪[k] by
        simp only [Spec.algebraMap, IsLocalRing.ResidueField.algebraMap_eq,
          IntegralModel.residueBaseMap]]
      exact M.specialFibre_borelPair.1.1.smooth
    exact smooth_of_generic_special_fibers ↥𝒪[k] k M.integralBorel.group.X.hom
  · let : IsClosedImmersion M.integralBorelMap.hom.hom.hom.left := M.integralBorel_closed
    exact Over.mono_of_mono_left _

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel
