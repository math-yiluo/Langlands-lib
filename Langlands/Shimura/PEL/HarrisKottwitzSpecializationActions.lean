import Langlands.Shimura.PEL.HarrisKottwitzFrobeniusBase
import Langlands.Shimura.PEL.HarrisKottwitzSpecialization
import Langlands.Cohomology.EtaleSmoothProperInertia.LiftLocallyConstant
import Langlands.Cohomology.EtaleFiniteness.LocallyConstantInverseImage
import Langlands.Geometry.EtaleInverseImageLinear

/-!
# Galois equivariance of the geometric fibres at a finite place
-/

noncomputable section

universe u wX wY wZ wW wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField IsDedekindDomain IsLocalRing
open Langlands.GaloisRepresentation Langlands.Shimura.DecompositionGroupAction
open Langlands.Cohomology
open Langlands.Cohomology.EtaleSmoothProperInertia
open Langlands.Cohomology.EtaleBaseChangeFiniteLevel
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
  EtaleCoefficientUniverseLift

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisKottwitz

section Coefficients

variable {M X Y Z W : Scheme.{u}} {R : Type u} [CommRing R]
  [HasDerivedCategory.{wX} (ModuleSheaf X R)] [HasDerivedCategory.{wY} (ModuleSheaf Y R)]
  [HasDerivedCategory.{wZ} (ModuleSheaf Z R)] [HasDerivedCategory.{wW} (ModuleSheaf W R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
  (𝓕 : ModuleSheaf M R) (n : ℕ)

/-- Cohomology pullback along a map over `M`, with coefficients pulled back from `M`. -/
def modelCohomologyPullback {p : X ⟶ M} {q : Y ⟶ M} (f : Y ⟶ X) (hf : f ≫ p = q) :
    (cohomology X R n).obj ((inverseImage p R).obj 𝓕) ⟶
      (cohomology Y R n).obj ((inverseImage q R).obj 𝓕) :=
  cohomologyPullbackWithCoefficients f R n ((projectionInverseImageIso R p q f hf).hom.app 𝓕)

theorem modelCohomologyPullback_comp {p : X ⟶ M} {q : Y ⟶ M} {r : Z ⟶ M}
    {f : Y ⟶ X} {g : Z ⟶ Y} {k : Z ⟶ X}
    (hf : f ≫ p = q) (hg : g ≫ q = r) (hk : k ≫ p = r) (e : g ≫ f = k) :
    modelCohomologyPullback 𝓕 n f hf ≫ modelCohomologyPullback 𝓕 n g hg =
      modelCohomologyPullback 𝓕 n k hk := by
  unfold modelCohomologyPullback
  rw [cohomologyPullbackWithCoefficients_comp, cohomologyPullbackWithCoefficients_congr R e]
  congr 1
  exact projectionInverseImageIso_coherence R g f p k q r e hf hk hg 𝓕

/-- Pullbacks around a commuting square over the coefficient model agree. -/
theorem modelCohomologyPullback_square {p : X ⟶ M} {q : Y ⟶ M} {r : Z ⟶ M} {s : W ⟶ M}
    {f : Y ⟶ X} {g : Z ⟶ X} {i : W ⟶ Y} {j : W ⟶ Z}
    (hf : f ≫ p = q) (hg : g ≫ p = r) (hi : i ≫ q = s) (hj : j ≫ r = s)
    (e : i ≫ f = j ≫ g) :
    modelCohomologyPullback 𝓕 n f hf ≫ modelCohomologyPullback 𝓕 n i hi =
      modelCohomologyPullback 𝓕 n g hg ≫ modelCohomologyPullback 𝓕 n j hj := by
  have h : (j ≫ g) ≫ p = s := by rw [Category.assoc, hg, hj]
  rw [modelCohomologyPullback_comp 𝓕 n hf hi h e,
    modelCohomologyPullback_comp 𝓕 n hg hj h rfl]

private def modelCohomologyFibreIso {B L : Type u} [CommRing B]
    [IsStrictlyHenselianLocalRing B] [Field L] [IsSepClosed L]
    {t : Spec (.of L) ⟶ Spec (.of B)} {π : X ⟶ Spec (.of B)} [Smooth π] [IsProper π]
    {πt : Y ⟶ Spec (.of L)} {i : Y ⟶ X}
    (sq : IsPullback πt i t π) {p : X ⟶ M} {q : Y ⟶ M} (e : i ≫ p = q)
    {N : ℕ} (hN₀ : N ≠ 0) (hNB : IsUnit (N : Γ(Spec (.of B), ⊤)))
    (h𝓕 : IsFiniteLocallyConstantEtaleSheaf 𝓕) (hN : N • 𝟙 𝓕 = 0) :
    (cohomology X R n).obj ((inverseImage p R).obj 𝓕) ≅
      (cohomology Y R n).obj ((inverseImage q R).obj 𝓕) := by
  have hNi : N • 𝟙 ((inverseImage p R).obj 𝓕) = 0 := by
    have h := congrArg (fun α => (inverseImage p R).map α) hN
    simpa only [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] using h
  exact geometricFibreCohomologyIso sq hN₀ hNB hNi
    (isSetFLC_sheafLift R _ (h𝓕.inverseImage p))
    ((projectionInverseImageIso R p q i e).app 𝓕) n

end Coefficients

section Fibres

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)

local notation "O" => HeightOneSpectrum.valuationSubringAtPrime F v
local notation "A" => Langlands.Cohomology.EtaleSmoothProperInertia.localClosureIntegers v
local notation "Ω" => AlgebraicClosure (Global.FiniteCompletion F v)
local notation "κ" => LocalResidueClosure v

private abbrev specMap {D E : Type u} [CommRing D] [CommRing E] (φ : D →+* E) :
    Spec (.of E) ⟶ Spec (.of D) :=
  Spec.map (CommRingCat.ofHom φ)

private theorem specMap_comp {D E H : Type u} [CommRing D] [CommRing E] [CommRing H]
    (φ : D →+* E) (ψ : E →+* H) :
    specMap (ψ.comp φ) = specMap ψ ≫ specMap φ := by
  rw [← Spec.map_comp]
  rfl

/-- The geometric generic point of the place localization from the global algebraic closure. -/
abbrev placeGeometricGenericPoint : Spec (.of (AlgebraicClosure F)) ⟶ Spec (.of O) :=
  specMap ((algebraMap F (AlgebraicClosure F)).comp (algebraMap O F))

local notation "tA" => specMap (valuationSubringToLocalClosureIntegers v)
local notation "tη" => specMap (ValuationSubring.subtype A)
local notation "ts" => specMap (residue A)
local notation "tbar" => placeGeometricGenericPoint v
local notation "cbar" => specMap (closureRingHom v)
local notation "aA" g:max => specMap (RingEquiv.toRingHom (localClosureIntegerAut v g))
local notation "aη" g:max => specMap (RingEquiv.toRingHom (AlgEquiv.toRingEquiv (g : LocalGroup v)))
local notation "as'" g:max =>
  specMap (RingEquiv.toRingHom (AlgEquiv.toRingEquiv (localResidueAction v g)))
local notation "σ" g:max =>
  localRestriction v (chosenClosureEmbedding (FinitePlace.embedding (K := F) v)) g
local notation "abar" g:max => specMap (RingEquiv.toRingHom (AlgEquiv.toRingEquiv (σ g)))

private theorem closureSpectrum_comp_globalPoint : cbar ≫ tbar = tη ≫ tA := by
  rw [← specMap_comp, ← specMap_comp, localClosureIntegers_genericMap]

private theorem integerSpectrum_over_place (g : LocalGroup v) : aA g ≫ tA = tA := by
  rw [← specMap_comp, localClosureIntegerAut_comp_base]

private theorem genericSpectrum_comm (g : LocalGroup v) : aη g ≫ tη = tη ≫ aA g := by
  rw [← specMap_comp, ← specMap_comp, localClosureIntegerAut_comp_generic]

private theorem residueSpectrum_comm (g : LocalGroup v) : as' g ≫ ts = ts ≫ aA g := by
  rw [← specMap_comp, ← specMap_comp, localClosureIntegerAut_comp_residue]

private theorem closureSpectrum_comm (g : LocalGroup v) : aη g ≫ cbar = cbar ≫ abar g := by
  rw [← specMap_comp, ← specMap_comp]
  congr 1
  exact RingHom.ext fun x => (closureRingHom_localRestriction v g x).symm

variable {X Xbar : Scheme.{u}}
  (f : X ⟶ Spec (.of (HeightOneSpectrum.valuationSubringAtPrime F v)))

/-- Base change of the place model to the strictly henselian valuation ring. -/
abbrev placeStrictModel : Scheme.{u} := pullback f tA

/-- The local geometric generic fibre using the algebraic closure of the completion. -/
abbrev placeCompletedGenericFibre : Scheme.{u} := pullback (pullback.snd f tA) tη

/-- The geometric special fibre of the place model, taken through its strictly henselian
base change. -/
abbrev placeGeometricSpecialFibre : Scheme.{u} := pullback (pullback.snd f tA) ts

/-- The geometric special fibre's map to the original place model. -/
abbrev placeGeometricSpecialProjection : placeGeometricSpecialFibre v f ⟶ X :=
  pullback.fst (pullback.snd f tA) ts ≫ pullback.fst f tA

local notation "XA" => placeStrictModel v f
local notation "Xη" => placeCompletedGenericFibre v f
local notation "Xs" => placeGeometricSpecialFibre v f
local notation "pA" => pullback.fst f tA
local notation "πA" => pullback.snd f tA
local notation "iη" => pullback.fst πA tη
local notation "πη" => pullback.snd πA tη
local notation "iS" => pullback.fst πA ts
local notation "pS" => placeGeometricSpecialProjection v f

private def strictModelMap (g : LocalGroup v) : XA ⟶ XA :=
  pullback.map f tA f tA (𝟙 X) (aA g) (𝟙 _) (by simp)
    (by simpa only [Category.comp_id] using (integerSpectrum_over_place v g).symm)

@[reassoc (attr := simp)]
private theorem strictModelMap_fst (g : LocalGroup v) : strictModelMap v f g ≫ pA = pA := by
  simp [strictModelMap]

@[reassoc (attr := simp)]
private theorem strictModelMap_snd (g : LocalGroup v) :
    strictModelMap v f g ≫ πA = πA ≫ aA g := by
  simp [strictModelMap]

private def localGenericFibreMap (g : LocalGroup v) : Xη ⟶ Xη :=
  pullback.map πA tη πA tη (strictModelMap v f g) (aη g) (aA g)
    (strictModelMap_snd v f g).symm (genericSpectrum_comm v g).symm

/-- The geometric special fibre map induced by a local Galois element on the residue closure. -/
def placeGeometricSpecialMap (g : LocalGroup v) : Xs ⟶ Xs :=
  pullback.map πA ts πA ts (strictModelMap v f g) (as' g) (aA g)
    (strictModelMap_snd v f g).symm (residueSpectrum_comm v g).symm

@[reassoc (attr := simp)]
private theorem localGenericFibreMap_fst (g : LocalGroup v) :
    localGenericFibreMap v f g ≫ iη = iη ≫ strictModelMap v f g := by
  simp [localGenericFibreMap]

@[reassoc (attr := simp)]
private theorem localGenericFibreMap_snd (g : LocalGroup v) :
    localGenericFibreMap v f g ≫ πη = πη ≫ aη g := by
  simp [localGenericFibreMap]

@[reassoc (attr := simp)]
private theorem placeGeometricSpecialMap_fst (g : LocalGroup v) :
    placeGeometricSpecialMap v f g ≫ iS = iS ≫ strictModelMap v f g := by
  simp [placeGeometricSpecialMap]

@[reassoc (attr := simp)]
theorem placeGeometricSpecialMap_over (g : LocalGroup v) :
    placeGeometricSpecialMap v f g ≫ pS = pS := by
  change placeGeometricSpecialMap v f g ≫ iS ≫ pA = iS ≫ pA
  simp

@[reassoc (attr := simp)]
theorem placeGeometricSpecialMap_residue (g : LocalGroup v) :
    placeGeometricSpecialMap v f g ≫ pullback.snd πA ts = pullback.snd πA ts ≫ as' g := by
  simp [placeGeometricSpecialMap]

variable {pbar : Xbar ⟶ X} {sbar : Xbar ⟶ Spec (.of (AlgebraicClosure F))}
  (sqbar : IsPullback pbar sbar f (placeGeometricGenericPoint v))

private def completedGenericProjection : Xη ⟶ Xbar :=
  sqbar.lift (iη ≫ pA) (πη ≫ cbar) (by
    rw [Category.assoc, pullback.condition, pullback.condition_assoc, Category.assoc,
      closureSpectrum_comp_globalPoint])

@[reassoc (attr := simp)]
private theorem completedGenericProjection_fst :
    completedGenericProjection v f sqbar ≫ pbar = iη ≫ pA := by
  simp [completedGenericProjection]

@[reassoc (attr := simp)]
private theorem completedGenericProjection_snd :
    completedGenericProjection v f sqbar ≫ sbar = πη ≫ cbar := by
  simp [completedGenericProjection]

private theorem completedGenericProjection_isPullback :
    IsPullback πη (completedGenericProjection v f sqbar) cbar sbar := by
  have big : IsPullback (completedGenericProjection v f sqbar ≫ pbar) πη f (cbar ≫ tbar) := by
    rw [completedGenericProjection_fst, closureSpectrum_comp_globalPoint]
    exact (IsPullback.of_hasPullback πA tη).paste_horiz (IsPullback.of_hasPullback f tA)
  exact (big.of_right (completedGenericProjection_snd v f sqbar) sqbar).flip

private theorem completedGenericProjection_comm (g : LocalGroup v) (gbar : Xbar ⟶ Xbar)
    (hg : gbar ≫ pbar = pbar) (hs : gbar ≫ sbar = sbar ≫ abar g) :
    localGenericFibreMap v f g ≫ completedGenericProjection v f sqbar =
      completedGenericProjection v f sqbar ≫ gbar := by
  apply sqbar.hom_ext
  · simp [hg]
  · rw [Category.assoc, completedGenericProjection_snd, localGenericFibreMap_snd_assoc,
      Category.assoc, hs, completedGenericProjection_snd_assoc]
    simpa only [Category.assoc] using congrArg (fun a => πη ≫ a) (closureSpectrum_comm v g)

section Cohomology

variable [Smooth f] [IsProper f] {R : Type u} [CommRing R] (𝓕 : ModuleSheaf X R)
  [HasDerivedCategory.{wX} (ModuleSheaf Xbar R)]
  [HasDerivedCategory.{wY} (ModuleSheaf (placeStrictModel v f) R)]
  [HasDerivedCategory.{wZ} (ModuleSheaf (placeCompletedGenericFibre v f) R)]
  [HasDerivedCategory.{wW} (ModuleSheaf (placeGeometricSpecialFibre v f) R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
  {N : ℕ} (hN₀ : N ≠ 0)
  (hNO : IsUnit (N : HeightOneSpectrum.valuationSubringAtPrime F v))
  (h𝓕 : IsFiniteLocallyConstantEtaleSheaf 𝓕) (hN : N • 𝟙 𝓕 = 0) (n : ℕ)

private theorem natCast_isUnit_on_spectrum {D E : Type u} [CommRing D] [CommRing E]
    (φ : D →+* E) {m : ℕ} (hm : IsUnit (m : D)) :
    IsUnit (m : Γ(Spec (.of E), ⊤)) := by
  simpa only [map_natCast] using (hm.map φ).map (Scheme.ΓSpecIso (.of E)).inv.hom

private def completedGenericCohomologyIso :
    (cohomology Xbar R n).obj ((inverseImage pbar R).obj 𝓕) ≅
      (cohomology Xη R n).obj ((inverseImage (iη ≫ pA) R).obj 𝓕) := by
  letI : IsStrictlyHenselianLocalRing (AlgebraicClosure F) :=
    IsStrictlyHenselianLocalRing.of_isSepClosed _
  letI : Smooth sbar :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) sqbar inferInstance
  letI : IsProper sbar :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) sqbar inferInstance
  exact modelCohomologyFibreIso 𝓕 n (completedGenericProjection_isPullback v f sqbar)
    (completedGenericProjection_fst v f sqbar) hN₀
    (natCast_isUnit_on_spectrum ((algebraMap F (AlgebraicClosure F)).comp (algebraMap O F)) hNO)
    h𝓕 hN

private def strictModelCohomologyFibreIso {L : Type u} [Field L] [IsSepClosed L]
    (t : Spec (.of L) ⟶ Spec (.of A))
    [HasDerivedCategory.{wZ} (ModuleSheaf (pullback πA t) R)] :
    (cohomology XA R n).obj ((inverseImage pA R).obj 𝓕) ≅
      (cohomology (pullback πA t) R n).obj ((inverseImage (pullback.fst πA t ≫ pA) R).obj 𝓕) := by
  letI := localClosureIntegers_isStrictlyHenselian v
  exact modelCohomologyFibreIso 𝓕 n (IsPullback.of_hasPullback πA t).flip (p := pA) rfl hN₀
    (natCast_isUnit_on_spectrum (valuationSubringToLocalClosureIntegers v) hNO) h𝓕 hN

/-- Compare the global geometric generic fibre with the geometric special fibre of a
smooth proper model. The two comparisons use the completed geometric generic fibre. -/
def placeGeometricSpecializationIso :
    (cohomology Xbar R n).obj ((inverseImage pbar R).obj 𝓕) ≅
      (cohomology Xs R n).obj ((inverseImage pS R).obj 𝓕) := by
  letI : IsSepClosed κ := (localClosureIntegers_isStrictlyHenselian v).isSepClosed_residueField
  exact completedGenericCohomologyIso v f sqbar 𝓕 hN₀ hNO h𝓕 hN n ≪≫
    (strictModelCohomologyFibreIso v f 𝓕 hN₀ hNO h𝓕 hN n tη).symm ≪≫
    strictModelCohomologyFibreIso v f 𝓕 hN₀ hNO h𝓕 hN n ts

/-- For a local Galois element, specialization intertwines pullback by its global restriction
with pullback by its residue action. Both pullbacks use coefficients from the model. -/
theorem placeGeometricSpecializationIso_equivariant
    (g : LocalGroup v) (gbar : Xbar ⟶ Xbar) (hg : gbar ≫ pbar = pbar)
    (hs : gbar ≫ sbar = sbar ≫ abar g) :
    modelCohomologyPullback 𝓕 n gbar hg ≫
        (placeGeometricSpecializationIso v f sqbar 𝓕 hN₀ hNO h𝓕 hN n).hom =
      (placeGeometricSpecializationIso v f sqbar 𝓕 hN₀ hNO h𝓕 hN n).hom ≫
        modelCohomologyPullback 𝓕 n (placeGeometricSpecialMap v f g)
          (placeGeometricSpecialMap_over v f g) := by
  let := (localClosureIntegers_isStrictlyHenselian v).isSepClosed_residueField
  let ebar := completedGenericCohomologyIso v f sqbar 𝓕 hN₀ hNO h𝓕 hN n
  let eη := strictModelCohomologyFibreIso v f 𝓕 hN₀ hNO h𝓕 hN n tη
  let es := strictModelCohomologyFibreIso v f 𝓕 hN₀ hNO h𝓕 hN n ts
  have hηover : localGenericFibreMap v f g ≫ (iη ≫ pA) = iη ≫ pA := by simp
  let actbar := modelCohomologyPullback 𝓕 n gbar hg
  let actA := modelCohomologyPullback 𝓕 n (strictModelMap v f g) (strictModelMap_fst v f g)
  let actη := modelCohomologyPullback 𝓕 n (localGenericFibreMap v f g) hηover
  let acts := modelCohomologyPullback 𝓕 n (placeGeometricSpecialMap v f g)
    (placeGeometricSpecialMap_over v f g)
  have hbar : actbar ≫ ebar.hom = ebar.hom ≫ actη := by
    have hcom := completedGenericProjection_fst v f sqbar
    exact modelCohomologyPullback_square 𝓕 n hg hcom hcom hηover
      (completedGenericProjection_comm v f sqbar g gbar hg hs).symm
  have hη : actA ≫ eη.hom = eη.hom ≫ actη :=
    modelCohomologyPullback_square 𝓕 n (strictModelMap_fst v f g) rfl rfl hηover
      (localGenericFibreMap_fst v f g).symm
  have hs' : actA ≫ es.hom = es.hom ≫ acts :=
    modelCohomologyPullback_square 𝓕 n (strictModelMap_fst v f g) rfl rfl
      (placeGeometricSpecialMap_over v f g) (placeGeometricSpecialMap_fst v f g).symm
  have hηinv : actη ≫ eη.inv = eη.inv ≫ actA := by
    rw [← cancel_mono eη.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, hη, Iso.inv_hom_id_assoc]
  change actbar ≫ (ebar.hom ≫ eη.inv ≫ es.hom) = (ebar.hom ≫ eη.inv ≫ es.hom) ≫ acts
  calc
    _ = ebar.hom ≫ actη ≫ eη.inv ≫ es.hom := by
      simpa only [Category.assoc] using congrArg (· ≫ (eη.inv ≫ es.hom)) hbar
    _ = ebar.hom ≫ eη.inv ≫ actA ≫ es.hom := by rw [← Category.assoc actη, hηinv, Category.assoc]
    _ = _ := by simp only [Category.assoc, hs']

end Cohomology

end Fibres

end Langlands.Shimura.PEL.HarrisKottwitz
