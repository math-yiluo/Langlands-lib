import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.MinimalRegularModel
import Langlands.AlgebraicGeometry.AffineStalkModelNeighbourhood
import Langlands.AlgebraicGeometry.FieldSmoothClosedPointStalkDimensionProof
import Langlands.AlgebraicGeometry.FieldSmoothTopologicalKrullDimProof
import Langlands.AlgebraicGeometry.HenselianBirationalSolution.BirationalZMT
import Langlands.AlgebraicGeometry.NormalStalkValuationSubring
import Langlands.AlgebraicGeometry.Picard.DiscreteValuationRingSelfProductLineBundleExtensionProof
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.Valuation.LocalSubring
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.DedekindBase

/-! # The specified generic fibre of a resolution of a curve model -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Langlands.AlgebraicGeometry
  (HasNormalStalks valuationRing_of_normal_dim_le_one isDominant_specMap_of_injective
    isOpenImmersion_spec_fractionRing_of_dvr fieldSmoothClosedPointStalkDimension
    fieldSmoothTopologicalKrullDim)

namespace Langlands.AbelianScheme

private theorem map_genericPoint_of_birational {Y X : Scheme.{u}} [IsIntegral Y]
    [IsIntegral X] (r : Y ⟶ X) (hr : IsBirational r) :
    r (genericPoint Y) = genericPoint X := by
  have h := hr.bijOn.mapsTo (x := genericPoint Y) (by simp [genericPoints_eq_singleton])
  simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using h

/-- The pullback of a proper birational morphism to a normal curve is governed by valuation
local rings. Any local ring in such a morphism lying above a valuation stalk is that stalk. -/
private theorem isIso_stalkMap_of_birational_of_valuationRing {Y X : Scheme.{u}}
    [IsIntegral Y] [IsIntegral X] (r : Y ⟶ X) (hr : IsBirational r) (y : Y)
    [ValuationRing (X.presheaf.stalk (r y))] : IsIso (r.stalkMap y) := by
  have hη : r (genericPoint Y) = genericPoint X := map_genericPoint_of_birational r hr
  have : IsIso (r.stalkMap (genericPoint Y)) :=
    hr.isIso_stalkMap _ (by simp [genericPoints_eq_singleton])
  let e := (X.presheaf.stalkCongr (Inseparable.of_eq hη)).hom
  let β : Y.presheaf.stalk y ⟶ X.functionField :=
    Y.presheaf.stalkSpecializes (genericPoint_specializes y) ≫ inv (r.stalkMap (genericPoint Y)) ≫ e
  have hinj : Function.Injective β.hom :=
    (ConcreteCategory.bijective_of_isIso (inv (r.stalkMap (genericPoint Y)) ≫ e)).1.comp
      (IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField)
  have he : r.stalkMap y ≫ β = X.presheaf.stalkSpecializes (genericPoint_specializes (r y)) := by
    rw [← Category.assoc, ← r.stalkSpecializes_stalkMap, Category.assoc, IsIso.hom_inv_id_assoc]
    change X.presheaf.stalkSpecializes _ ≫
      X.presheaf.stalkSpecializes (specializes_of_eq hη.symm) = _
    rw [TopCat.Presheaf.stalkSpecializes_comp]
  have hcomp : β.hom.comp (r.stalkMap y).hom =
      algebraMap (X.presheaf.stalk (r y)) X.functionField := by
    rw [← CommRingCat.hom_comp, he]
    rfl
  have hbij := bijective_rangeRestrict_comp_of_valuationRing (r.stalkMap y).hom β.hom hcomp
  have hβ : Function.Bijective β.hom.rangeRestrict :=
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), β.hom.rangeRestrict_surjective⟩
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ((Function.Bijective.of_comp_iff' hβ (r.stalkMap y).hom).mp hbij)

private theorem proper_birational_isIso_of_normal_dim_le_one {Y X : Scheme.{u}}
    [IsIntegral Y] [IsIntegral X] [IsLocallyNoetherian X]
    (r : Y ⟶ X) [IsProper r] (hr : IsBirational r) (hX : HasNormalStalks X)
    (hdim : topologicalKrullDim X ≤ 1) : IsIso r := by
  have hη := map_genericPoint_of_birational r hr
  have : IsDominant r := by
    constructor
    change Dense (Set.range r)
    have h : {genericPoint X} ⊆ Set.range r := Set.singleton_subset_iff.mpr ⟨_, hη⟩
    have hclosure := closure_mono h
    rw [(genericPoint_spec X).def] at hclosure
    exact dense_iff_closure_eq.mpr (le_antisymm (Set.subset_univ _) hclosure)
  have : LocallyQuasiFinite r := by
    rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
    refine top_unique fun y _ => ?_
    rw [Scheme.Hom.mem_quasiFiniteLocus]
    have := (hX (r y)).2
    have := valuationRing_of_normal_dim_le_one
      ((ringKrullDim_stalk_le_topologicalKrullDim (r y)).trans hdim)
    have := isIso_stalkMap_of_birational_of_valuationRing r hr y
    exact RingHom.QuasiFinite.of_finite
      (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (r.stalkMap y)).2)
  have : IsIso (r.stalkMap (genericPoint Y)) :=
    hr.isIso_stalkMap _ (by simp [genericPoints_eq_singleton])
  have : IsOpenImmersion r :=
    Langlands.AlgebraicGeometry.HenselianBirationalSolution.isOpenImmersion_of_surjective_genericStalkMap
      r hX (ConcreteCategory.bijective_of_isIso (r.stalkMap (genericPoint Y))).2
  exact (isIso_iff_isOpenImmersion_and_surjective r).mpr
    ⟨inferInstance, surjective_of_isDominant_of_isClosed_range r r.isClosedMap.isClosed_range⟩

/-- A smooth proper geometrically connected curve over a field is integral. -/
theorem isIntegral_smoothProperCurve {K : Type u} [Field K] {C : Scheme.{u}}
    {c : C ⟶ Spec (.of K)} (hc : IsSmoothProperCurve c) : IsIntegral C := by
  have : SmoothOfRelativeDimension 1 c := hc.1
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyConnected c := hc.2.2
  have : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsRegular C := IsRegular.of_smooth c
  exact IsRegular.isIntegral C

/-- A smooth proper geometrically connected curve over a field has Krull dimension one. -/
theorem topologicalKrullDim_smoothProperCurve {K : Type u} [Field K] {C : Scheme.{u}}
    {c : C ⟶ Spec (.of K)} (hc : IsSmoothProperCurve c) : topologicalKrullDim C = 1 := by
  have : IsIntegral C := isIntegral_smoothProperCurve hc
  have : IsProper c := hc.2.1
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  apply le_antisymm (fieldSmoothTopologicalKrullDim K C c 1 hc.1 ‹_›)
  obtain ⟨z, _, hz⟩ := (isClosed_univ (X := C)).exists_closed_singleton Set.univ_nonempty
  simpa only [fieldSmoothClosedPointStalkDimension K C c 1 hc.1 z hz, Nat.cast_one] using
    ringKrullDim_stalk_le_topologicalKrullDim z

section Dvr

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {C X Y : Scheme.{u}} {c : C ⟶ Spec (.of K)} {x : X ⟶ Spec (.of R)} {i : C ⟶ X}

/-- A flat model of a smooth proper geometrically connected curve over a DVR is integral. -/
theorem isIntegral_of_smoothProperCurve_genericFibre (hc : IsSmoothProperCurve c) [Flat x]
    (hi : IsPullback i c x (Spec.algebraMap R K)) : IsIntegral X := by
  have : IsIntegral C := isIntegral_smoothProperCurve hc
  have : IsLocallyNoetherian (Spec (.of R)) := inferInstance
  have : IsOpenImmersion (Spec.algebraMap R K) := isOpenImmersion_spec_fractionRing_of_dvr R K
  have : IsDominant (Spec.algebraMap R K) :=
    isDominant_specMap_of_injective (algebraMap R K) (IsFractionRing.injective R K)
  have : IsSchemeTheoreticallyDominant (Spec.algebraMap R K) :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  have : QuasiCompact i := MorphismProperty.of_isPullback (P := @QuasiCompact) hi.flip inferInstance
  have : IsSchemeTheoreticallyDominant i := IsSchemeTheoreticallyDominant.of_isPullback hi.flip
  have : IsReduced X := IsSchemeTheoreticallyDominant.isReduced i
  have : IsDominant i := inferInstance
  have h := ((IrreducibleSpace.isIrreducible_univ C).image i i.continuous.continuousOn).closure
  rw [Set.image_univ, i.denseRange.closure_eq] at h
  have : IrreducibleSpace X := (irreducibleSpace_def X).mpr h
  exact isIntegral_of_irreducibleSpace_of_isReduced X

/-- The pullback of a proper birational modification along the specified generic-fibre
inclusion is isomorphic to the original smooth proper curve. -/
theorem isIso_properBirational_genericFibre (hc : IsSmoothProperCurve c)
    (hi : IsPullback i c x (Spec.algebraMap R K)) [IsIntegral X] [IsIntegral Y]
    (r : Y ⟶ X) [IsProper r] (hr : IsBirational r) : IsIso (pullback.snd r i) := by
  have : IsIntegral C := isIntegral_smoothProperCurve hc
  have : SmoothOfRelativeDimension 1 c := hc.1
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsRegular C := IsRegular.of_smooth c
  have : IsOpenImmersion (Spec.algebraMap R K) := isOpenImmersion_spec_fractionRing_of_dvr R K
  have : IsOpenImmersion i :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hi.flip inferInstance
  let P := pullback r i
  let a : P ⟶ Y := pullback.fst r i
  let q : P ⟶ C := pullback.snd r i
  have hP : IsPullback a q r i := IsPullback.of_hasPullback r i
  have : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (pullback.fst r i))
  have : IsProper q := inferInstanceAs (IsProper (pullback.snd r i))
  have hm : genericPoint Y ∈ Set.range a := by
    change _ ∈ Set.range (pullback.fst r i)
    rw [Scheme.Pullback.range_fst, Set.mem_preimage, map_genericPoint_of_birational r hr,
      ← genericPoint_eq_of_isOpenImmersion i]
    exact Set.mem_range_self _
  obtain ⟨p, _⟩ := hm
  have : Nonempty P := ⟨p⟩
  have : IsIntegral P := isIntegral_of_isOpenImmersion a
  have hη : q (genericPoint P) = genericPoint C := by
    apply i.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← hP.w, Scheme.Hom.comp_apply,
      genericPoint_eq_of_isOpenImmersion a, map_genericPoint_of_birational r hr,
      genericPoint_eq_of_isOpenImmersion i]
  have hq : IsBirational q := by
    refine ⟨?_, ?_⟩
    · simpa only [genericPoints_eq_singleton, Set.bijOn_singleton] using hη
    · intro p hp
      rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hp
      subst p
      exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
        (Scheme.stalkMapIsoOfIsPullback hP (genericPoint P) (genericPoint Y)
          (genericPoint_eq_of_isOpenImmersion a))).mp
        (hr.isIso_stalkMap _ (by simp [genericPoints_eq_singleton]))
  have hnormal : HasNormalStalks C := fun z ↦ ⟨inferInstance, IsRegular.isIntegrallyClosed_stalk z⟩
  have hdim : topologicalKrullDim C ≤ 1 := (topologicalKrullDim_smoothProperCurve hc).le
  exact proper_birational_isIso_of_normal_dim_le_one q hq hnormal hdim

/-- The unique lift of the given generic-fibre inclusion through a proper birational
modification of integral models. -/
def properBirationalGenericFibreLift (hc : IsSmoothProperCurve c)
    (hi : IsPullback i c x (Spec.algebraMap R K)) [IsIntegral X] [IsIntegral Y]
    (r : Y ⟶ X) [IsProper r] (hr : IsBirational r) : C ⟶ Y :=
  letI := isIso_properBirational_genericFibre hc hi r hr
  inv (pullback.snd r i) ≫ pullback.fst r i

/-- The lift realizes the pullback of the modification over the given curve. -/
theorem isPullback_properBirationalGenericFibreLift (hc : IsSmoothProperCurve c)
    (hi : IsPullback i c x (Spec.algebraMap R K)) [IsIntegral X] [IsIntegral Y]
    (r : Y ⟶ X) [IsProper r] (hr : IsBirational r) :
    IsPullback (properBirationalGenericFibreLift hc hi r hr) (𝟙 C) r i := by
  have := isIso_properBirational_genericFibre hc hi r hr
  exact (IsPullback.of_hasPullback r i).of_iso' (asIso (pullback.snd r i)).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [properBirationalGenericFibreLift]) (by simp) (by simp) (by simp)

/-- A morphism lifting the original generic-fibre inclusion is unique. -/
theorem properBirationalGenericFibreLift_unique (hc : IsSmoothProperCurve c)
    (hi : IsPullback i c x (Spec.algebraMap R K)) [IsIntegral X] [IsIntegral Y]
    (r : Y ⟶ X) [IsProper r] (hr : IsBirational r) (j : C ⟶ Y) (hj : j ≫ r = i) :
    j = properBirationalGenericFibreLift hc hi r hr := by
  have := isIso_properBirational_genericFibre hc hi r hr
  let k := pullback.lift j (𝟙 C) (by simpa using hj : j ≫ r = 𝟙 C ≫ i)
  have hk : k = inv (pullback.snd r i) := by
    apply (cancel_mono (pullback.snd r i)).mp
    simp [k]
  calc
    j = k ≫ pullback.fst r i := (pullback.lift_fst ..).symm
    _ = properBirationalGenericFibreLift hc hi r hr := by rw [hk]; rfl

/-- An integral model of an integral generic fibre is flat over the DVR. -/
theorem flat_of_integral_specifiedGenericFibre [IsIntegral C] [IsIntegral X]
    (hi : IsPullback i c x (Spec.algebraMap R K)) : Flat x := by
  have : IsOpenImmersion (Spec.algebraMap R K) := isOpenImmersion_spec_fractionRing_of_dvr R K
  have : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hi.flip ‹_›
  refine flat_of_forall_genericPoint_map_eq _ fun y hy ↦ ?_
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hy
  have hy' : y = genericPoint X := (show IsGenericPoint y Set.univ from hy).eq (genericPoint_spec X)
  have hK : c (genericPoint C) = genericPoint (Spec (.of K)) := Subsingleton.elim _ _
  rw [hy', ← genericPoint_eq_of_isOpenImmersion i, ← Scheme.Hom.comp_apply, hi.w,
    Scheme.Hom.comp_apply, hK, genericPoint_eq_of_isOpenImmersion (Spec.algebraMap R K)]

/-- A proper birational regular modification of a curve model is a regular proper model
with the specified generic fibre, and its inclusion lifts the specified inclusion in `X`. -/
theorem exists_regularProperModel_of_properBirational (hc : IsSmoothProperCurve c)
    [IsProper x] (hi : IsPullback i c x (Spec.algebraMap R K)) [IsIntegral X] [IsIntegral Y]
    [IsRegular Y] (r : Y ⟶ X) [IsProper r] (hr : IsBirational r) :
    ∃ j : C ⟶ Y, IsRegularProperModel c (r ≫ x) j ∧ j ≫ r = i := by
  have : IsIntegral C := isIntegral_smoothProperCurve hc
  let j := properBirationalGenericFibreLift hc hi r hr
  have hJ := isPullback_properBirationalGenericFibreLift hc hi r hr
  have hgeneric : IsPullback j c (r ≫ x) (Spec.algebraMap R K) := by
    simpa only [Category.id_comp] using hJ.paste_vert hi
  exact ⟨j, ⟨‹_›, inferInstance, flat_of_integral_specifiedGenericFibre hgeneric, hgeneric⟩,
    by simpa only [Category.id_comp] using hJ.w⟩

end Dvr

end Langlands.AbelianScheme
