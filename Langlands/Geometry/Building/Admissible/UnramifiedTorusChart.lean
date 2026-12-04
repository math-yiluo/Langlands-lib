import Langlands.Geometry.Building.Admissible.IntegerAdapted
import Langlands.BruhatTits.IntegralModels.UnramifiedFixedBuildingPairRecovery
import Langlands.BruhatTits.IntegralModels.UnramifiedNeutralPairReference
import Langlands.Geometry.Building.IntegralConjugacyApartmentContainment
import Langlands.Geometry.Building.SpecialTorusIntegralModelReduction
import Langlands.GroupScheme.IntegralModel.ResidueMaximalSplitTorus
import Langlands.GroupScheme.Torus.HenselianContainingMaximal

/-! # Common apartments for the bounded points of a split torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels
open Langlands.Geometry.Building.IntegerValuationBuildingData

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (C : MaximalUnramified.BuildingData F H)
  {T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  {j : T.toGrp ⟶ H}

/-- The images of bounded torus points fix each point of a chart containing the torus. -/
theorem boundedTorus_smul_enlargedChart
    {h : rationalPoints H} {φ : T ⟶ C.S}
    (hj : j = CommGroupScheme.groupHom φ ≫ C.i ≫ (H.innerIso h).hom)
    (a : C.EnlargedApartment) {t : rationalPoints T.toGrp}
    (ht : t ∈ characterValuationKernel (MaximalUnramified.valuation F) T.toGrp) :
    rationalPoints.map j t • C.enlargedTranslatedApartmentMap h a =
      C.enlargedTranslatedApartmentMap h a := by
  have hreduced := C.apartment.map_torusUnits_smul_apartmentMap
    (MaximalUnramified.valuation F) C.centralizer C.isOmegaCompatible φ t ht a.1
  have hχ := IntegerValuation.map_mem_characterValuationKernel
    (MaximalUnramified.valuation F) j ht
  rw [← IntegerValuation.realCharacterValuation_ker] at hχ
  have hzero : (valuationHom (MaximalUnramified.valuation F) H
      (rationalPoints.map j t)).toAdd = 0 := by
    change (IntegerValuation.realCharacterValuation (MaximalUnramified.valuation F) H
      (rationalPoints.map j t)).toAdd = 0
    rw [MonoidHom.mem_ker.mp hχ, toAdd_one]
  apply Prod.ext
  · change rationalPoints.map j t • (h • C.apartmentMap a.1) = h • C.apartmentMap a.1
    rw [hj, ← Category.assoc, rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
    change (h * rationalPoints.map (CommGroupScheme.groupHom φ ≫ C.i) t * h⁻¹) •
        (h • C.apartmentMap a.1) = h • C.apartmentMap a.1
    simp only [mul_smul, inv_smul_smul, hreduced]
  · change (h • a.2) - (valuationHom (MaximalUnramified.valuation F) H
      (rationalPoints.map j t)).toAdd = h • a.2
    rw [hzero, sub_zero]

/-- Two points fixed by the bounded subgroup of a split torus lie in one
translated enlarged apartment whose torus contains that split torus. -/
theorem exists_common_enlargedTorusChart_of_fixed (hj : IsSplitSubtorus j)
    (y z : C.EnlargedBuilding)
    (hy : ∀ t ∈ characterValuationKernel (MaximalUnramified.valuation F) T.toGrp,
      rationalPoints.map j t • y = y)
    (hz : ∀ t ∈ characterValuationKernel (MaximalUnramified.valuation F) T.toGrp,
      rationalPoints.map j t • z = z) :
    ∃ (h : rationalPoints H) (φ : T ⟶ C.S) (a b : C.EnlargedApartment),
      j = CommGroupScheme.groupHom φ ≫ C.i ≫ (H.innerIso h).hom ∧
      C.enlargedTranslatedApartmentMap h a = y ∧ C.enlargedTranslatedApartmentMap h b = z := by
  let R := fixedFieldIntegers F
  let K := inertiaFixedField F
  let k := IsLocalRing.ResidueField R
  let : IsDiscreteValuationRing R := fixedFieldIntegersIsDVR_of_valuesFromBase F
    (fixedFieldValuesFromBase F)
  let : HenselianLocalRing R := fixedFieldIntegersIsHenselian F
  let : IsAlgClosed k := (fixedFieldResidueIsAlgClosure F).isAlgClosed
  obtain ⟨M, hM, hMp⟩ := exists_smoothBuildingPairModel_of_vertexInputs
    vertexOneStabilizerMaximalBounded maximalBoundedIntegralModel IntegralModel.smoothIntersection
    F H C y.1 z.1
  let : Smooth H.X.hom := C.isConnectedReductive.smooth
  let : ConnectedSpace H.X.left := C.isConnectedReductive.connectedSpace
  let N := M.relativeComponentModelDataOfSmooth hM H.geometricallyConnected_of_connected
  have hfull : N.full.integralPoints = characterValuationKernel (MaximalUnramified.valuation F) H ⊓
      C.pointwiseFixer {y.1, z.1} := by
    simpa only [N, IntegralModel.relativeComponentModelDataOfSmooth_full] using hMp
  have hb : (characterValuationKernel (MaximalUnramified.valuation F) T.toGrp).map
      (rationalPoints.map j) ≤ N.full.integralPoints := by
    rw [hfull]
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨IntegerValuation.map_mem_characterValuationKernel _ j ht,
      C.apartment.mem_pointwiseFixer.mpr ?_⟩
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact congrArg Prod.fst (hy t ht)
    · rw [Set.mem_singleton_iff.mp hw]
      exact congrArg Prod.fst (hz t ht)
  obtain ⟨U, iU, eU, hU, hiU, hUgen⟩ :=
    IntegralModel.SplitTorusClosure.exists_isSplitTorus_genericTorusMap_eq_of_bounded
      N.full (MaximalUnramified.valuation F) (SpecialTorusIntegralModel.valuation_units_eq_one F)
      j hj.1 hj.2 hb
  let : GeometricallyConnected U.toGrp.X.hom := hU.isReductive.geometricallyConnected
  let i₀ := RelativeIdentityComponent.factor iU N.isRelativeComponent
  have hi₀comp : i₀ ≫ N.inclusion.hom = iU :=
    RelativeIdentityComponent.factor_comp iU N.isRelativeComponent
  have hi₀ : IsClosedSubgroup i₀ :=
    N.isRelativeComponent.isClosedSubgroup_of_comp (hi₀comp ▸ hiU)
  have heU : N.neutral.genericHom i₀ = CommGroupScheme.groupHom eU.hom ≫ j := by
    have hi := N.inclusion.generic_comm
    rw [Category.comp_id] at hi
    change (GroupScheme.baseChange (Spec.algebraMap R K)).map i₀ ≫ N.neutral.genericIso.hom = _
    rw [← hi, ← Category.assoc, ← Functor.map_comp, hi₀comp]
    exact hUgen
  let : Smooth N.neutral.group.X.hom := N.neutral_smooth
  let : IsAffineHom N.neutral.group.X.hom := N.neutral.affine
  let : GeometricallyConnected N.neutral.group.X.hom := N.neutral_geometricallyConnected
  let : ConnectedSpace ((GroupScheme.baseChange (Spec.algebraMap R k)).obj N.neutral.group).X.left :=
    connectedSpace_baseChange_of_geometricallyConnected N.neutral.group (Spec.algebraMap R k)
  let L := HenselianTorusLifting.containingMaximalData (k := k)
    IsLocalRing.residue_surjective i₀ hU hi₀
  have hL : IsSplitTorus L.torus.toGrp :=
    L.relativeTorus.isSplitTorus_of_henselian (k := k) IsLocalRing.residue_surjective
  have hLmax := L.residueMaximal.isMaximalSplitTorus (hL.baseChange (Spec.algebraMap R k))
  let ref := neutralPairApartmentReference C N y.1 z.1 (le_of_eq hfull.symm)
  have href : IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (Spec.algebraMap R K)).obj ref.torus)
      (N.neutral.genericHom ref.inclusion) := by
    rw [ref.generic_comm]
    exact (C.isMaximalSplitTorus.comp_iso (H.innerIso ref.translatingPoint)).iso_comp
      { hom := CommGroupScheme.groupHom ref.genericIso.hom
        inv := CommGroupScheme.groupHom ref.genericIso.inv
        hom_inv_id := congrArg CommGroupScheme.groupHom ref.genericIso.hom_inv_id
        inv_hom_id := congrArg CommGroupScheme.groupHom ref.genericIso.inv_hom_id }
  let c := N.neutral.henselianSplitTorusConjugatorOfResidueGeneric N.neutral_smooth
    (k := k) IsLocalRing.residue_surjective C.isConnectedReductive hL ref.isSplit
    ref.isClosed hLmax href
  let h := (c.genericPoint N.neutral)⁻¹ * ref.translatingPoint
  have hq : C.i ≫ (H.innerIso ref.translatingPoint).hom =
      CommGroupScheme.groupHom ref.genericIso.inv ≫ N.neutral.genericHom ref.inclusion := by
    rw [ref.generic_comm, ← Category.assoc]
    change _ = CommGroupScheme.groupHom (ref.genericIso.inv ≫ ref.genericIso.hom) ≫ _
    rw [Iso.inv_hom_id]
    exact (Category.id_comp _).symm
  let e := ref.genericIso.symm ≪≫
    ((CommGroupScheme.baseChange (Spec.algebraMap R K)).mapIso c.torusIso).symm
  have he : C.i ≫ (H.innerIso h).hom =
      CommGroupScheme.groupHom e.hom ≫ N.neutral.genericHom L.inclusion :=
    c.inverse_translated_generic_comm N.neutral ref.translatingPoint ref.genericIso.symm hq
  let ψ : T ⟶ (CommGroupScheme.baseChange (Spec.algebraMap R K)).obj L.torus :=
    eU.inv ≫ Additive.ofMul ((GroupScheme.baseChange (Spec.algebraMap R K)).map L.subtorusHom)
  have hψ : CommGroupScheme.groupHom ψ ≫ N.neutral.genericHom L.inclusion = j := by
    change (CommGroupScheme.groupHom eU.inv ≫
      (GroupScheme.baseChange (Spec.algebraMap R K)).map L.subtorusHom) ≫
      ((GroupScheme.baseChange (Spec.algebraMap R K)).map L.inclusion ≫ N.neutral.genericIso.hom) = j
    rw [Category.assoc, ← Category.assoc _ _ N.neutral.genericIso.hom,
      ← Functor.map_comp, L.contains]
    change CommGroupScheme.groupHom eU.inv ≫ N.neutral.genericHom i₀ = j
    rw [heU, ← Category.assoc]
    change CommGroupScheme.groupHom (eU.inv ≫ eU.hom) ≫ j = j
    rw [Iso.inv_hom_id]
    exact Category.id_comp _
  have hc : (c.genericPoint N.neutral)⁻¹ ∈
      characterValuationKernel (MaximalUnramified.valuation F) H ⊓ C.pointwiseFixer {y.1, z.1} := by
    rw [← hfull]
    apply N.neutralPoints_le_full
    rw [N.neutralPoints_eq]
    exact N.neutral.integralPoints.inv_mem (c.genericPoint_mem_integralPoints N.neutral)
  have hfix := C.apartment.mem_pointwiseFixer.mp hc.2
  refine ⟨h, ψ ≫ e.inv, (ref.firstCoordinate, h⁻¹ • y.2),
    (ref.secondCoordinate, h⁻¹ • z.2), ?_, ?_, ?_⟩
  · rw [he]
    change j = (CommGroupScheme.groupHom ψ ≫ CommGroupScheme.groupHom e.inv) ≫
        CommGroupScheme.groupHom e.hom ≫ N.neutral.genericHom L.inclusion
    rw [Category.assoc, ← Category.assoc (CommGroupScheme.groupHom e.inv),
      show CommGroupScheme.groupHom e.inv ≫ CommGroupScheme.groupHom e.hom = 𝟙 _ from
        congrArg CommGroupScheme.groupHom e.inv_hom_id, Category.id_comp, hψ]
  · refine Prod.ext ?_ (smul_inv_smul _ _)
    change h • C.apartmentMap ref.firstCoordinate = y.1
    rw [mul_smul, ref.first_eq]
    exact hfix _ (by simp)
  · refine Prod.ext ?_ (smul_inv_smul _ _)
    change h • C.apartmentMap ref.secondCoordinate = z.1
    rw [mul_smul, ref.second_eq]
    exact hfix _ (by simp)

/-- The split-torus locus is the common fixed set of its bounded rational points. -/
theorem mem_enlargedTorusLocus_iff_fixed (hj : IsSplitSubtorus j) {y : C.EnlargedBuilding} :
    y ∈ C.enlargedTorusLocus j ↔
      ∀ t ∈ characterValuationKernel (MaximalUnramified.valuation F) T.toGrp,
        rationalPoints.map j t • y = y := by
  constructor
  · rintro ⟨h, φ, hφ, a, rfl⟩ t ht
    exact C.boundedTorus_smul_enlargedChart hφ a ht
  · intro hy
    obtain ⟨h, φ, a, _, hφ, ha, _⟩ := C.exists_common_enlargedTorusChart_of_fixed hj y y hy hy
    exact ⟨h, φ, hφ, a, ha⟩

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
