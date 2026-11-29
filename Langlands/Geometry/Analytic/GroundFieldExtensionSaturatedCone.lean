import Langlands.Geometry.Analytic.GroundFieldExtensionRefinedCone
import Langlands.Geometry.Analytic.FibreProductLocalizedLimit

/-! # The saturated cone of the retained scalar-extended charts -/

noncomputable section

universe u u' v

namespace Langlands.Analytic.FibreProduct.GroundFieldExtension

open CategoryTheory Limits AffinoidAtlasPresentation SaturatedAtlasPresentation
open AffinoidAtlasPresentation.GroundFieldExtension
  (retainedPresentation retainedMap retainedMap_comp)

section OriginalConeLeg

variable {L : Type u'} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
  {T R : SaturatedAtlasPresentation.{u', v, v} L}
  {A B P : AffinoidAtlasPresentation.{u', v, v} L}

private abbrev saturatedHom (f : CompatibleStrongHom A B) : ofSaturation A ⟶ ofSaturation B :=
  f.saturationExtension

private def originalConeLeg (a : T ⟶ ofSaturation A) : CompatibleStrongHom T.presentation A :=
  (T.saturationIso.hom ≫ a).originalRestriction

private theorem saturationExtension_originalConeLeg (a : T ⟶ ofSaturation A) :
    (originalConeLeg a).saturationExtension =
      (T.saturationIso.hom ≫ a : ofSaturation T.presentation ⟶ ofSaturation A) :=
  StrongHom.saturationExtension_originalRestriction _

private theorem originalConeLeg_comp (a : T ⟶ ofSaturation A) (f : CompatibleStrongHom A B) :
    originalConeLeg (a ≫ (show ofSaturation A ⟶ ofSaturation B from f.saturationExtension)) =
      (originalConeLeg a).comp f := by
  apply CompatibleStrongHom.saturationExtensionEquiv.injective
  change (originalConeLeg _).saturationExtension = ((originalConeLeg a).comp f).saturationExtension
  rw [saturationExtension_originalConeLeg, CompatibleStrongHom.saturationExtension_comp]
  change T.saturationIso.hom ≫ (a ≫ (show ofSaturation A ⟶ ofSaturation B from f.saturationExtension)) =
    (show ofSaturation T.presentation ⟶ ofSaturation A from (originalConeLeg a).saturationExtension) ≫
      (show ofSaturation A ⟶ ofSaturation B from f.saturationExtension)
  rw [saturationExtension_originalConeLeg, Category.assoc]

private theorem originalConeLeg_injective :
    Function.Injective (originalConeLeg : (T ⟶ ofSaturation A) → _) := by
  intro a b h
  apply (cancel_epi T.saturationIso.hom).1
  exact (saturationExtension_originalConeLeg a).symm.trans
    ((congrArg CompatibleStrongHom.saturationExtension h).trans (saturationExtension_originalConeLeg b))

private theorem saturatedLift_comp
    (s : R ⟶ T) (a : T ⟶ ofSaturation A)
    (l : CompatibleStrongHom R.presentation P) (p : CompatibleStrongHom P A)
    (h : l.comp p = (geometricCompatibleMap s).comp (originalConeLeg a)) :
    (R.saturationIso.inv ≫ (show ofSaturation R.presentation ⟶ ofSaturation P from l.saturationExtension)) ≫
      (show ofSaturation P ⟶ ofSaturation A from p.saturationExtension) = s ≫ a := by
  let l' : ofSaturation R.presentation ⟶ ofSaturation P := l.saturationExtension
  let p' : ofSaturation P ⟶ ofSaturation A := p.saturationExtension
  let s' : ofSaturation R.presentation ⟶ ofSaturation T.presentation :=
    (geometricCompatibleMap s).saturationExtension
  let a' : ofSaturation T.presentation ⟶ ofSaturation A := (originalConeLeg a).saturationExtension
  have he : l' ≫ p' = s' ≫ a' :=
    (CompatibleStrongHom.saturationExtension_comp l p).symm.trans
      ((congrArg CompatibleStrongHom.saturationExtension h).trans
        (CompatibleStrongHom.saturationExtension_comp _ _))
  have hs : s' ≫ T.saturationIso.hom = R.saturationIso.hom ≫ s :=
    (saturationComparisonNatIso (K := L)).hom.naturality s
  have ha : a' = T.saturationIso.hom ≫ a := saturationExtension_originalConeLeg a
  change (R.saturationIso.inv ≫ l') ≫ p' = s ≫ a
  calc
    (R.saturationIso.inv ≫ l') ≫ p' = R.saturationIso.inv ≫ (s' ≫ a') := by rw [Category.assoc, he]
    _ = R.saturationIso.inv ≫ ((R.saturationIso.hom ≫ s) ≫ a) := by rw [ha, ← Category.assoc s', hs]
    _ = s ≫ a := by rw [Category.assoc R.saturationIso.hom, ← Category.assoc R.saturationIso.inv,
        R.saturationIso.inv_hom_id, Category.id_comp]

end OriginalConeLeg

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : AffinoidAtlasPresentation.{u, v, v} K}
  (f : CompatibleStrongHom A C) (g : CompatibleStrongHom B C)
  [Small.{v} (chartSystem f g).Space]
  (hA : A.atlas.HasAllLocalDomains) (hB : B.atlas.HasAllLocalDomains)
  (hC : C.atlas.HasAllLocalDomains)
  (L : Type u') [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]

local notation "Aₗ" => retainedPresentation K L A
local notation "Bₗ" => retainedPresentation K L B
local notation "Cₗ" => retainedPresentation K L C
local notation "Pₗ" => retainedPresentation K L (smallPresentation f g hA hB hC)
local notation "p" => extendedSmallFst f g hA hB hC L
local notation "q" => extendedSmallSnd f g hA hB hC L
local notation "F" => retainedMap K L f
local notation "G" => retainedMap K L g
local notation "pₛ" => saturatedHom (p)
local notation "qₛ" => saturatedHom (q)
local notation "Fₛ" => saturatedHom (F)
local notation "Gₛ" => saturatedHom (G)

private theorem retainedSmall_condition : (p).comp (F) = (q).comp (G) := by
  let p₀ := smallFstHom f g hA hB hC
  let q₀ := smallSndHom f g hA hB hC
  exact (retainedMap_comp K L p₀ f).symm.trans
    ((congrArg (retainedMap K L) (smallFstHom_comp f g hA hB hC)).trans
      (retainedMap_comp K L q₀ g))

private theorem saturatedSmall_exists_refinedLift
    {T : SaturatedAtlasPresentation.{u', max u' v, max u' v} L}
    (a : T ⟶ ofSaturation (Aₗ)) (b : T ⟶ ofSaturation (Bₗ)) (hab : a ≫ (Fₛ) = b ≫ (Gₛ)) :
    ∃ (R : SaturatedAtlasPresentation.{u', max u' v, max u' v} L) (s : R ⟶ T),
      s.IsQuasiIso ∧ ∃ l : R ⟶ ofSaturation (Pₗ), l ≫ (pₛ) = s ≫ a ∧ l ≫ (qₛ) = s ≫ b := by
  let a₀ := originalConeLeg a
  let b₀ := originalConeLeg b
  have hc : a₀.comp (F) = b₀.comp (G) :=
    (originalConeLeg_comp a (F)).symm.trans
      ((congrArg originalConeLeg hab).trans (originalConeLeg_comp b (G)))
  let S := extendedConeSourceSelection f g L hA hB T.hasAllLocalDomains a₀ b₀ hc
  let R := T.refiningSubpresentation S
  let s : R ⟶ T := T.refiningSubatlasInclusion S
  let l := extendedRefinedConeLift f g L hA hB hC T.hasAllLocalDomains a₀ b₀ hc
  let l' : R ⟶ ofSaturation (Pₗ) := R.saturationIso.inv ≫ l.saturationExtension
  refine ⟨R, s, isQuasiIso_refiningSubatlasInclusion S, l', ?_, ?_⟩
  · apply saturatedLift_comp s a l (p)
    exact (extendedRefinedConeLift_comp_fst f g L hA hB hC T.hasAllLocalDomains a₀ b₀ hc).trans
      (CompatibleStrongHom.subatlasInclusion_comp a₀ S.carrier S.locally_refining).symm
  · apply saturatedLift_comp s b l (q)
    exact (extendedRefinedConeLift_comp_snd f g L hA hB hC T.hasAllLocalDomains a₀ b₀ hc).trans
      (CompatibleStrongHom.subatlasInclusion_comp b₀ S.carrier S.locally_refining).symm

/-- Saturating the retained cone gives the refined strong pullback property
for arbitrary saturated extension-field test objects. -/
theorem saturatedRetainedSmall_isRefinedStrongPullback :
    IsRefinedStrongPullback (pₛ) (qₛ) (Fₛ) (Gₛ) := by
  refine ⟨?_, fun _ a b hab => saturatedSmall_exists_refinedLift f g hA hB hC L a b hab, ?_⟩
  · exact (CompatibleStrongHom.saturationExtension_comp (p) (F)).symm.trans
      ((congrArg CompatibleStrongHom.saturationExtension (retainedSmall_condition f g hA hB hC L)).trans
        (CompatibleStrongHom.saturationExtension_comp (q) (G)))
  · intro T a b hp hq
    apply originalConeLeg_injective
    apply extendedSmall_hom_ext f g hA hB hC L
    · exact (originalConeLeg_comp a (p)).symm.trans
        ((congrArg originalConeLeg hp).trans (originalConeLeg_comp b (p)))
    · exact (originalConeLeg_comp a (q)).symm.trans
        ((congrArg originalConeLeg hq).trans (originalConeLeg_comp b (q)))

/-- The saturated retained cone gives an actual pullback in the full
extension-field analytic localization. -/
theorem localizedRetainedSmall_isPullback :
    IsPullback (localizationFunctor.map (pₛ)) (localizationFunctor.map (qₛ))
      (localizationFunctor.map (Fₛ)) (localizationFunctor.map (Gₛ)) :=
  (saturatedRetainedSmall_isRefinedStrongPullback f g hA hB hC L).isPullback

end Langlands.Analytic.FibreProduct.GroundFieldExtension
