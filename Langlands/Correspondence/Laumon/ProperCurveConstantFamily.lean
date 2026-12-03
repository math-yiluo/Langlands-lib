import Langlands.Correspondence.Laumon.ChartSpecializationDevissage
import Langlands.Correspondence.Laumon.ConstantFamilyFiniteSupport
import Langlands.Correspondence.Laumon.ConstantFamilyProperExchange
import Langlands.Correspondence.Laumon.StrictChartSmoothUnit
import WeilConjectures.TraceFormula.FieldDualizable
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.ProperNoetherianBase
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ProperLowerStarEllAdic

/-!
# Specialization of constant families on proper smooth curves

The vanishing cycles are supported on the finite complement of a dense open. Proper exchange
and proper base change reduce invertibility of the pushed-forward specialization to the case
of a point. Conservativity on finite support then gives invertible specialization on the curve.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {k κ : Type u} [Field k] [Field κ] [Finite κ]
  {A : Type u} [CommRing A] (ι : A →+* endStrictRing κ) {X : Scheme.{u}}
  {Y : Over (Spec (.of k))} {f : X ⟶ Spec (.of A)} {g : X ⟶ Y.left}
  {b : Spec (.of A) ⟶ Spec (.of k)}

omit [Finite κ] in
private theorem isPullback_constantFamily_strictChart (h : IsPullback g f Y.hom b) :
    IsPullback (strictChartProjection ι f ≫ g) (strictChartMap ι f (Category.comp_id f)) Y.hom
      (strictChartProjection ι (𝟙 _) ≫ b) :=
  (isPullback_strictChartMap ι f (Category.comp_id f)).flip.paste_horiz h

variable (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "DΛ(" X ")" => DerivedCategory
  (CategoryTheory.Mod _ (condensedRingObj Λ X))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem isIso_specialization_pushforward_of_isProper
    (hℓ : ringChar κ ≠ ℓ)
    [IsProper Y.hom] (h : IsPullback g f Y.hom b) (K : Dᵇc(Y.left)⟦Λ⟧) :
    IsIso (chartSpecialization Λ (𝟙 (Spec (.of A)))
      (R((strictChartMap ι f (Category.comp_id f))_*⟦Λ⟧).obj
        (L((strictChartProjection ι f ≫ g)^*⟦Λ⟧).obj K.obj))) := by
  let p := strictChartProjection ι f ≫ g
  let r := strictChartProjection ι (𝟙 (Spec (.of A))) ≫ b
  let q := strictChartMap ι f (Category.comp_id f)
  let B := R((Y.hom)_*⟦Λ⟧).obj K.obj
  have hB := boundedConstructible_rightDerivedLowerStar_obj_of_isProper_padicAlgClRingObj
    ℓ (𝟙 (Spec (.of k))) Y.hom K.obj K.property
  let Bc : Dᵇc((point k).left)⟦Λ⟧ := ⟨B, hB⟩
  have hpb : IsPullback p q Y.hom r := isPullback_constantFamily_strictChart ι h
  have : IsNoetherian (strictChart ι (𝟙 (Spec (.of A)))) := isNoetherian_strictChart _ _
  have hbc := isIso_baseChangeMap_app_padicAlgCl_of_isProper ℓ (𝟙 _) r hpb.toCommSq hpb K.obj
    K.property
  let e : (L((r)^*⟦Λ⟧).obj B) ≅ R((q)_*⟦Λ⟧).obj (L((p)^*⟦Λ⟧).obj K.obj) :=
    @asIso _ _ _ _ ((baseChangeMap Λ hpb.toCommSq).app K.obj) hbc
  have hη := isIso_strictChart_unit_of_smooth (ℓ := ℓ) hℓ ι (𝟙 (Spec (.of A)))
  have hs := isIso_chartSpecialization_of_triangEnvelope_isDualizable ℓ (Y := point k)
    (𝟙 (Spec (.of A))) r hη Bc (ObjectProperty.le_triangEnvelope _ _ (isDualizable_point ℓ Bc))
  exact (isIso_chartSpecialization_iff_of_iso Λ (𝟙 _) e).1 hs

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Specialization of a bounded constructible complex on a proper smooth integral curve, pulled
back to a constant family over the end trait. -/
theorem isIso_chartSpecialization_of_properCurve_constantFamily
    (hℓ : ringChar κ ≠ ℓ)
    [IsProper Y.hom] [Smooth Y.hom] [IsIntegral Y.left] (hd : topologicalKrullDim Y.left ≤ 1)
    (h : IsPullback g f Y.hom b) (K : Dᵇc(Y.left)⟦Λ⟧) :
    IsIso (chartSpecialization Λ f (L((strictChartProjection ι f ≫ g)^*⟦Λ⟧).obj K.obj)) := by
  let p := strictChartProjection ι f ≫ g
  let r := strictChartProjection ι (𝟙 (Spec (.of A))) ≫ b
  let q := strictChartMap ι f (Category.comp_id f)
  let qₛ := strictChartSpecialMap ι f (Category.comp_id f)
  let M := traitNearbyModel ι f
  let N := traitNearbyModel ι (𝟙 (Spec (.of A)))
  let B := L((p)^*⟦Λ⟧).obj K.obj
  have hpb : IsPullback p q Y.hom r := isPullback_constantFamily_strictChart ι h
  have : IsProper q := MorphismProperty.of_isPullback (P := @IsProper) hpb inferInstance
  have : IsProper f := MorphismProperty.of_isPullback (P := @IsProper) h inferInstance
  have : LocallyOfFiniteType (strictChartStructure ι f) := inferInstance
  have : QuasiCompact (strictChartStructure ι f) := inferInstance
  have hB := boundedConstructible_leftDerivedUpperStar_obj_of_scheme Λ p K.obj K.property
  have hi : IsPullback M.i qₛ q N.i := isPullback_strictChartSpecialMap ι f (Category.comp_id f)
  have hε := isPullback_traitNearbyGenericMap ι f (Category.comp_id f)
  have hpush := isZero_rightDerivedLowerStar_chartVanishingCycles_of_isIso ℓ
    (φ := traitNearbyModelMap ι f (Category.comp_id f)) rfl hi hε B hB
    (isIso_specialization_pushforward_of_isProper ι ℓ hℓ h K)
  obtain ⟨U, _, _, _, _, _, j, _, hK⟩ :=
    exists_isOpenImmersion_triangEnvelope_isDualizable ℓ Y K
  obtain ⟨T, t, ht, htrange⟩ := exists_finite_complement_of_isOpenImmersion Y.hom hd j.left
  let fU := pullback.snd U.hom b
  let gU := pullback.fst U.hom b
  obtain ⟨v, hv, hvg⟩ := exists_constantFamily_map (IsPullback.of_hasPullback U.hom b) h j.left j.w
  have : IsOpenImmersion v :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hvg.flip inferInstance
  let pU := strictChartProjection ι fU ≫ gU
  let vₛ := strictChartSpecialMap ι v hv
  have hcomp : strictChartMap ι v hv ≫ p = pU ≫ j.left := by
    dsimp only [p, pU]
    rw [← Category.assoc, strictChartMap_projection, Category.assoc, hvg.w, Category.assoc]
  have : Smooth (j.left ≫ Y.hom) := inferInstance
  have : Smooth U.hom := j.w ▸ ‹Smooth (j.left ≫ Y.hom)›
  have : Smooth fU := inferInstanceAs (Smooth (pullback.snd U.hom b))
  have hη := isIso_strictChart_unit_of_smooth (ℓ := ℓ) hℓ ι fU
  have hlisse := isIso_chartSpecialization_of_triangEnvelope_isDualizable ℓ fU pU hη _ hK
  have hopen := (isIso_map_chartSpecialization_pullback_iff Λ ι v hv hcomp K.obj).2 hlisse
  have hzero := (isZero_upperStar_chartVanishingCycles_iff Λ f vₛ B).2 hopen
  let pₛ := M.i ≫ p
  let tₛ := pullback.fst pₛ t
  have hpbₛ : IsPullback pₛ qₛ Y.hom (N.i ≫ r) := hi.paste_horiz hpb
  have htₛ : IsFinite (tₛ ≫ qₛ) := by
    exact MorphismProperty.of_isPullback (P := @IsFinite)
      ((IsPullback.of_hasPullback pₛ t).flip.paste_vert hpbₛ) ht
  have hvₛ : IsPullback vₛ ((traitNearbyModel ι fU).i ≫ pU) pₛ j.left := by
    simpa only [Category.assoc] using ((isPullback_strictChartSpecialMap ι v hv).flip.paste_vert
      (isPullback_strictChartMap ι v hv)).paste_vert hvg
  let s := strictChartSpecialConstants ι (𝟙 (Spec (.of A)))
  let Yₛ := Over.mk (qₛ ≫ s)
  let Sₛ := Over.mk s
  let qOver : Yₛ ⟶ Sₛ := Over.homMk qₛ
  have : IsIso s := by
    dsimp [s, strictChartSpecialConstants]
    infer_instance
  have : IsProper qₛ := MorphismProperty.of_isPullback (P := @IsProper) hi ‹IsProper q›
  have : LocallyOfFiniteType Sₛ.hom := inferInstanceAs (LocallyOfFiniteType s)
  have : QuasiCompact Sₛ.hom := inferInstanceAs (QuasiCompact s)
  have : IsSeparated Sₛ.hom := inferInstanceAs (IsSeparated s)
  have : LocallyOfFiniteType Yₛ.hom := inferInstanceAs (LocallyOfFiniteType (qₛ ≫ s))
  have : QuasiCompact Yₛ.hom := inferInstanceAs (QuasiCompact (qₛ ≫ s))
  have : IsSeparated Yₛ.hom := inferInstanceAs (IsSeparated (qₛ ≫ s))
  have : IsFinite (tₛ ≫ qOver.left) := htₛ
  have : CharP (endConstants κ) (ringChar κ) :=
    charP_of_injective_ringHom (endConstantsHom κ).injective (ringChar κ)
  have : Fact (ringChar (endConstants κ)).Prime :=
    ⟨ringChar.eq (endConstants κ) (ringChar κ) ▸ CharP.char_is_prime κ (ringChar κ)⟩
  have : Fact (ringChar (endConstants κ) ≠ ℓ) :=
    ⟨ringChar.eq (endConstants κ) (ringChar κ) ▸ hℓ⟩
  let Φ : Dᵇc(Yₛ.left)⟦Λ⟧ := ⟨chartVanishingCycles Λ f B,
    boundedConstructible_chartVanishingCycles_padicAlgCl ℓ hℓ B hB⟩
  have hz : IsZero Φ.obj := by
    refine isZero_of_isZero_rightDerivedLowerStar_of_isFinite qOver tₛ Φ (fun y hy ↦ ?_) hpush
    refine ⟨_, vₛ, MorphismProperty.of_isPullback (P := @IsOpenImmersion) hvₛ.flip inferInstance,
      ?_, hzero⟩
    change y ∉ Set.range (pullback.fst pₛ t).base at hy
    rw [range_base_of_isPullback (IsPullback.of_hasPullback pₛ t), htrange] at hy
    change y ∈ Set.range vₛ.base
    rw [range_base_of_isPullback hvₛ]
    exact not_not.mp hy
  exact (Triangle.isZero₃_iff_isIso₁ _
    (chosenCoconeTriangle_distinguished (chartSpecialization Λ f B))).1 hz

end Langlands.Henniart.Laumon
