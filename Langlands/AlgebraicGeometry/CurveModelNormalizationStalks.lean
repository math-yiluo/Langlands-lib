import Langlands.AlgebraicGeometry.DvrStableNormalization.NormalStalks
import Langlands.AlgebraicGeometry.Picard.DvrAbelianGeometry
import StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.StalkBaseChange
import StacksFrontier.AlgebraicGeometry.NormalProperModel.Basic
import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties

/-! # The specified generic fibre and completed stalks of a normalized model -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Langlands.AlgebraicGeometry

section NormalOpen

variable {X U : Scheme.{u}}
  (hX : ∀ W : X.Opens, IsCompact (W : Set X) → (irreducibleComponents W).Finite)
  (i : U ⟶ X) [IsOpenImmersion i] [IsNormal U]

private theorem isIso_normalization_over_opensRange :
    IsIso (X.stacksNormalization hX ∣_ i.opensRange) :=
  X.isIso_normalization_restrict_of_isNormal hX i.opensRange (isNormal_of_iso i.isoOpensRange.symm)

/-- The inclusion of a specified normal open subscheme into the absolute normalization. -/
def normalizationOpenLift : U ⟶ X.normalizationScheme hX :=
  letI := isIso_normalization_over_opensRange hX i
  i.isoOpensRange.hom ≫ inv (X.stacksNormalization hX ∣_ i.opensRange) ≫
    (X.stacksNormalization hX ⁻¹ᵁ i.opensRange).ι

/-- Pulling back the normalization along a normal open immersion gives the identity of the open. -/
theorem isPullback_normalizationOpenLift :
    IsPullback (normalizationOpenLift hX i) (𝟙 U) (X.stacksNormalization hX) i := by
  let ν := X.stacksNormalization hX
  let := isIso_normalization_over_opensRange hX i
  let e := i.isoOpensRange ≪≫ (asIso (ν ∣_ i.opensRange)).symm
  exact (isPullback_morphismRestrict ν i.opensRange).flip.of_iso'
    e (Iso.refl _) i.isoOpensRange (Iso.refl _)
    (by simp [e, normalizationOpenLift, ν]) (by simp [e]) (by simp [ν]) (by simp)

end NormalOpen

section Dvr

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {C X : Scheme.{u}} {p : X ⟶ Spec (.of R)} {c : C ⟶ Spec (.of K)} {i : C ⟶ X}

private theorem isNormal_of_smooth_over_field [Smooth c] : IsNormal C := by
  refine (isNormal_iff_stalk_normal C).2 fun z => ?_
  let A := C.presheaf.stalk z
  have hr : IsRegularLocalRing A := Smooth.isRegularLocalRing_stalkFLT (f := c) z
  have : IsDomain A := IsRegularLocalRing.isDomainFLT A
  have := Langlands.CommutativeAlgebra.regularLocalFactorial A hr
  exact ⟨inferInstanceAs (IsDomain A), inferInstanceAs (IsIntegrallyClosed A)⟩

/-- The original generic-fibre square stays cartesian after lifting a smooth generic
fibre to the absolute normalization. The lift composes to the given map into the model. -/
theorem normalization_smoothGenericFibre
    (hX : ∀ W : X.Opens, IsCompact (W : Set X) → (irreducibleComponents W).Finite)
    [Smooth c] (hi : IsPullback i c p (Spec.algebraMap R K)) :
    ∃ j : C ⟶ X.normalizationScheme hX,
      IsPullback j c (X.stacksNormalization hX ≫ p) (Spec.algebraMap R K) ∧
      j ≫ X.stacksNormalization hX = i := by
  have : IsOpenImmersion (Spec.algebraMap R K) := isOpenImmersion_spec_fractionRing_of_dvr R K
  have : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hi.flip ‹_›
  have : IsNormal C := isNormal_of_smooth_over_field (c := c)
  have hj := isPullback_normalizationOpenLift hX i
  exact ⟨_, by simpa only [Category.id_comp] using hj.paste_vert hi,
    by simpa only [Category.id_comp] using hj.w⟩

/-- Away from the closed fibre of a model with specified smooth generic fibre, each
local ring is regular. -/
theorem isRegularLocalRing_stalk_of_ne_closedPoint [Smooth c]
    (hi : IsPullback i c p (Spec.algebraMap R K)) (x : X) (hx : p x ≠ IsLocalRing.closedPoint R) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  have : IsOpenImmersion (Spec.algebraMap R K) := isOpenImmersion_spec_fractionRing_of_dvr R K
  have : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hi.flip ‹_›
  have h := (Picard.DvrAbelianGeometry.eq_bot_or_eq_closedPoint (p x)).resolve_right hx
  let η : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : p x = (Spec.algebraMap R K) η := h.trans <| PrimeSpectrum.ext
    (Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)).symm
  obtain ⟨z, rfl, _⟩ := Scheme.exists_preimage_of_isPullback hi x η hη
  have := Smooth.isRegularLocalRing_stalkFLT (f := c) z
  exact IsRegularLocalRing.of_ringEquiv (asIso (i.stalkMap z)).commRingCatIsoToRingEquiv.symm

private theorem isNormalRing_completion_of_regular (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    IsNormalRing (AdicCompletion (IsLocalRing.maximalIdeal A) A) := by
  let B := AdicCompletion (IsLocalRing.maximalIdeal A) A
  have hr : IsRegularLocalRing B := isRegularLocalRing_iff_adicCompletion_maximalIdeal.mp ‹_›
  have : IsDomain B := IsRegularLocalRing.isDomainFLT B
  have := Langlands.CommutativeAlgebra.regularLocalFactorial B hr
  exact IsNormalRing.of_isIntegrallyClosed B

local notation "O" => AdicCompletion (IsLocalRing.maximalIdeal R) R

private theorem surjective_dvrCompletion_fst (p : X ⟶ Spec (.of R)) :
    Function.Surjective (pullback.fst p (Spec.algebraMap R O)) := by
  have : Module.FaithfullyFlat R O := AdicCompletion.faithfullyFlat_of_le_ringJacobson _
    (by rw [← Ideal.jacobson_bot]; exact IsLocalRing.maximalIdeal_le_jacobson ⊥)
  intro x
  obtain ⟨z, hz⟩ := (PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := O)) (p x)
  obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback p (Spec.algebraMap R O)) x z
    (show p x = PrimeSpectrum.comap (algebraMap R O) z from hz.symm)
  exact ⟨y, hy⟩

/-- Every singular point is the image of a singular point above the closed fibre of the
completed base, and all such images are singular. -/
theorem singularPoints_eq_image_dvrCompletion_closedFibre [Smooth c] [LocallyOfFiniteType p]
    (hi : IsPullback i c p (Spec.algebraMap R K)) :
    let Y := pullback p (Spec.algebraMap R O)
    let π : Y ⟶ X := pullback.fst p (Spec.algebraMap R O)
    {x : X | ¬IsRegularLocalRing (X.presheaf.stalk x)} =
      π '' {y : Y | p (π y) = IsLocalRing.closedPoint R ∧
        ¬IsRegularLocalRing (Y.presheaf.stalk y)} := by
  intro Y π
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd p (Spec.algebraMap R O))
  have hreg (y : Y) (hy : p (π y) = IsLocalRing.closedPoint R) :
      IsRegularLocalRing (X.presheaf.stalk (π y)) ↔ IsRegularLocalRing (Y.presheaf.stalk y) := by
    rw [isRegularLocalRing_iff_adicCompletion_maximalIdeal (A := X.presheaf.stalk (π y)),
      isRegularLocalRing_iff_adicCompletion_maximalIdeal (A := Y.presheaf.stalk y)]
    let e := stalkMapAdicCompletionEquiv R (IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing p y hy
    exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e, fun _ => IsRegularLocalRing.of_ringEquiv e.symm⟩
  ext x
  constructor
  · intro hx
    have hclosed : p x = IsLocalRing.closedPoint R := by
      by_contra h
      exact hx (isRegularLocalRing_stalk_of_ne_closedPoint hi x h)
    obtain ⟨y, hy⟩ := surjective_dvrCompletion_fst p x
    change π y = x at hy
    subst x
    exact ⟨y, ⟨hclosed, fun hr => hx ((hreg y hclosed).mpr hr)⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hsing⟩, rfl⟩
    exact fun hr => hsing ((hreg y hy).mp hr)

/-- For a scheme with smooth generic fibre, normality of all completed local rings is
equivalent to normality of the completed local rings over the closed point after extending
the DVR to its completion. -/
theorem normal_completedStalks_iff_dvrCompletion_closedFibre [Smooth c]
    (hi : IsPullback i c p (Spec.algebraMap R K)) :
    (∀ x : X, IsNormalRing (AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
      (X.presheaf.stalk x))) ↔
    (let Y := pullback p (Spec.algebraMap R O)
     let π : Y ⟶ X := pullback.fst p (Spec.algebraMap R O)
     ∀ y : Y, p (π y) = IsLocalRing.closedPoint R →
       IsNormalRing (AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
         (Y.presheaf.stalk y))) := by
  let g := Spec.algebraMap R O
  let Y := pullback p g
  let π : Y ⟶ X := pullback.fst p g
  have hfg := (IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing
  constructor
  · intro hn
    dsimp only
    intro y hy
    exact IsNormalRing.congr (stalkMapAdicCompletionEquiv R hfg p y hy) (hn (π y))
  · intro hn x
    by_cases hx : p x = IsLocalRing.closedPoint R
    · obtain ⟨y, hy⟩ := surjective_dvrCompletion_fst p x
      have hclosed : p (π y) = IsLocalRing.closedPoint R := hy ▸ hx
      have e := stalkMapAdicCompletionEquiv R hfg p y hclosed
      rw [← hy]
      exact IsNormalRing.congr e.symm (hn y hclosed)
    · have := isRegularLocalRing_stalk_of_ne_closedPoint hi x hx
      exact isNormalRing_completion_of_regular _

end Dvr

end Langlands.AlgebraicGeometry
