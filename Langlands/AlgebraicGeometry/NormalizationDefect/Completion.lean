import Langlands.AlgebraicGeometry.CurveNormalizationProof
import StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.GenericPoints
import StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.RegularBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.LocalizationBaseChange
import StacksFrontier.AlgebraicGeometry.NormalizationQuotient.Defs
import StacksFrontier.AlgebraicGeometry.Properties.Serre
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Finite normalizations over a completed local curve -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open CommRingCat (ofHom)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AlgebraicGeometry.Defect

variable {S D Y Z Z' Y' : Scheme.{u}}

private theorem regular_of_finite_normal {X B : Scheme.{u}} [IsNormal X]
    [IsLocallyNoetherian B] (g : X ⟶ B) [IsFinite g] (hB : topologicalKrullDim B ≤ 1) :
    StacksIsRegular X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  have h := ((isNormal_iff_hasPropertySk_two_and_isRegularInCodimension_one X).mp
    inferInstance).2
  apply ((isRegular_tfae X).out 1 2).mpr
  refine ⟨inferInstance, fun x => h x ?_⟩
  rw [Nat.cast_one]
  exact (Stacks.AlgebraicGeometry.NormalizationQuotient.ringKrullDim_stalk_le_topologicalKrullDim
    X x).trans (g.topologicalKrullDim_le_of_locallyQuasiFinite.trans hB)

private theorem normal_completed {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (a : Spec (.of A) ⟶ S) [Flat a] [IsPreimmersion a] (hA : ringKrullDim A ≤ 1)
    (i : D ⟶ Spec (.of (AdicCompletion (maximalIdeal A) A))) [IsIso i]
    (z : Z ⟶ S) [IsFinite z] [IsNormal Z] {f : Z' ⟶ Z} {z' : Z' ⟶ D}
    (sq : IsPullback f z' z ((i ≫ Spec.map (ofHom (algebraMap A
      (AdicCompletion (maximalIdeal A) A)))) ≫ a)) : IsNormal Z' := by
  let c := Spec.map (ofHom (algebraMap A (AdicCompletion (maximalIdeal A) A)))
  let t := pullback.snd z a
  have : IsNormal (pullback z a) := isNormal_of_flat_preimmersion (pullback.fst z a)
  have hr := regular_of_finite_normal t ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).le.trans hA)
  have : IsNormal (pullback t c) :=
    isNormal_of_isRegular _ ((isRegular_pullback_completion_iff A _ t).mp hr)
  have s := (sq.flip.of_bot' (IsPullback.of_hasPullback z a).flip).of_bot'
    (IsPullback.of_hasPullback t c).flip
  exact normal_of_pullback_iso s
where
  normal_of_pullback_iso {X W T V : Scheme.{u}} [IsNormal W] {g : X ⟶ T} {k : X ⟶ W}
      {j : T ⟶ V} [IsIso j] {m : W ⟶ V} (t : IsPullback g k j m) : IsNormal X := by
    have : IsIso k := t.isIso_snd_of_isIso
    exact isNormal_of_flat_preimmersion k

private theorem normalization_of_flat [AlgebraicGeometry.IsNoetherian Y]
    {ξ : Z ⟶ Y} (h : IsCurveNormalization ξ) {e : Y' ⟶ Y} [Flat e]
    {f : Z' ⟶ Z} {ξ' : Z' ⟶ Y'} (sq : IsPullback ξ' f e ξ) [IsNormal Z'] :
    IsCurveNormalization ξ' := by
  obtain ⟨hfin, _, U, hU, hv, hi⟩ := h
  have : AlgebraicGeometry.IsNoetherian Z := stacks_isNoetherian_of_locallyOfFiniteType ξ
  have : Flat f := MorphismProperty.of_isPullback sq (inferInstance : Flat e)
  refine ⟨MorphismProperty.of_isPullback sq.flip hfin, inferInstance, e ⁻¹ᵁ U, ?_, ?_, ?_⟩
  · apply (dense_iff_closure_eq.mpr (genericPoints.closure (α := Y'))).mono
    exact fun _ hp => genericPoints_mem_dense_open U.isOpen hU (e.mem_genericPoints_of_flat hp)
  · apply (dense_iff_closure_eq.mpr (genericPoints.closure (α := Z'))).mono
    intro p hp
    change e (ξ' p) ∈ U
    rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
    exact genericPoints_mem_dense_open (ξ ⁻¹ᵁ U).isOpen hv (f.mem_genericPoints_of_flat hp)
  · have t := (isPullback_morphismRestrict ξ' (e ⁻¹ᵁ U)).paste_vert sq
    rw [← morphismRestrict_ι] at t
    exact (t.of_bot' (isPullback_morphismRestrict ξ U)).isIso_fst_of_isIso

/-- Over a Noetherian scheme of dimension at most one, a finite cover's
normalization remains a normalization after completing the base at any point. -/
theorem normalization_completed [AlgebraicGeometry.IsNoetherian S] (hdim : topologicalKrullDim S ≤ 1)
    (y : Y ⟶ S) [IsFinite y] {ξ : Z ⟶ Y} (h : IsCurveNormalization ξ)
    {B : Type u} [CommRing B] [IsLocalRing B] (d : Spec (.of B) ⟶ S)
    (hd : let A := S.presheaf.stalk (d (closedPoint B))
          ∃ e : AdicCompletion (maximalIdeal A) A ≃+* B,
            ∀ a, e (algebraMap A _ a) = (Scheme.stalkClosedPointTo d).hom a)
    {v : Y' ⟶ Y} {y' : Y' ⟶ Spec (.of B)} (sy : IsPullback v y' y d)
    {f : Z' ⟶ Z} {ξ' : Z' ⟶ Y'} (sq : IsPullback ξ' f v ξ) : IsCurveNormalization ξ' := by
  let x := d (closedPoint B)
  let A := S.presheaf.stalk x
  let c := ofHom (algebraMap A (AdicCompletion (maximalIdeal A) A))
  obtain ⟨i, hi⟩ := hd
  have he : c ≫ i.toCommRingCatIso.hom = Scheme.stalkClosedPointTo d := by
    ext a
    exact hi a
  have de : d = (Spec.map i.toCommRingCatIso.hom ≫ Spec.map c) ≫ S.fromSpecStalk x := by
    rw [← Spec.map_comp, he, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have : Flat (S.fromSpecStalk x) := flat_fromSpecStalk S x
  have : Flat (Spec.map c) := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Flat d := by rw [de]; infer_instance
  have : Flat v := MorphismProperty.of_isPullback sy.flip (inferInstance : Flat d)
  have : IsFinite ξ := h.1
  have : IsNormal Z := h.2.1
  have : AlgebraicGeometry.IsNoetherian Y := stacks_isNoetherian_of_locallyOfFiniteType y
  have : IsNormal Z' := by
    apply normal_completed (A := A) (S.fromSpecStalk x)
      ((Stacks.AlgebraicGeometry.NormalizationQuotient.ringKrullDim_stalk_le_topologicalKrullDim S x).trans hdim)
      (Spec.map i.toCommRingCatIso.hom) (ξ ≫ y) (f := f) (z' := ξ' ≫ y')
    have tt := sq.flip.paste_vert sy
    rw [de] at tt
    exact tt
  exact normalization_of_flat h sq

end Langlands.AlgebraicGeometry.Defect
