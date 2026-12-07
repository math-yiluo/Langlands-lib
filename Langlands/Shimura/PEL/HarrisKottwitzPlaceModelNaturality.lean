import Langlands.Shimura.PEL.HarrisKottwitzPlaceSpecializationNaturality

/-! # Naturality of specialization at a finite place along morphisms of models -/

noncomputable section

universe u w₁ w₂ w₃ w₄ wX wY wZ wW wX' wY' wZ' wW' wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open IsDedekindDomain IsLocalRing Langlands.Global Langlands.Shimura.DecompositionGroupAction
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.HarrisKottwitz

section Mixed

variable {X Y X₁ X₂ Y₁ Y₂ : Scheme.{u}} {R : Type u} [CommRing R]
  [HasDerivedCategory.{w₁} (ModuleSheaf X₁ R)] [HasDerivedCategory.{w₂} (ModuleSheaf X₂ R)]
  [HasDerivedCategory.{w₃} (ModuleSheaf Y₁ R)] [HasDerivedCategory.{w₄} (ModuleSheaf Y₂ R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
  {Φ : Y ⟶ X} {𝓕 : ModuleSheaf X R} {𝓖 : ModuleSheaf Y R}
  (a : (inverseImage Φ R).obj 𝓕 ⟶ 𝓖) (n : ℕ)

/-- The coefficient map `(q ≫ Φ)^* 𝓕 ⟶ q^* 𝓖` obtained from `a : Φ^* 𝓕 ⟶ 𝓖`. -/
def modelCoefficientChange (q : Y₁ ⟶ Y) :
    (inverseImage (q ≫ Φ) R).obj 𝓕 ⟶ (inverseImage q R).obj 𝓖 :=
  (projectionInverseImageIso R Φ (q ≫ Φ) q rfl).inv.app 𝓕 ≫ (inverseImage q R).map a

/-- Cohomology pullback along `g : Y₁ ⟶ X₁` lying over `Φ : Y ⟶ X`, from coefficients
pulled back from `𝓕` on `X` to coefficients pulled back from `𝓖` on `Y`, through
`a : Φ^* 𝓕 ⟶ 𝓖`. -/
def modelMixedPullback {p : X₁ ⟶ X} {q : Y₁ ⟶ Y} (g : Y₁ ⟶ X₁) (hg : g ≫ p = q ≫ Φ) :
    (cohomology X₁ R n).obj ((inverseImage p R).obj 𝓕) ⟶
      (cohomology Y₁ R n).obj ((inverseImage q R).obj 𝓖) :=
  modelCohomologyPullback 𝓕 n g hg ≫ (cohomology Y₁ R n).map (modelCoefficientChange a q)

omit [HasDerivedCategory.{w₁} (ModuleSheaf X₁ R)] [HasDerivedCategory.{w₂} (ModuleSheaf X₂ R)]
  [HasDerivedCategory.{w₃} (ModuleSheaf Y₁ R)] [HasDerivedCategory.{w₄} (ModuleSheaf Y₂ R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)] in
private theorem coefficient_paste {q₁ : Y₁ ⟶ Y} {q₂ : Y₂ ⟶ Y} (w : Y₂ ⟶ Y₁)
    (hw : w ≫ q₁ = q₂) (hw' : w ≫ q₁ ≫ Φ = q₂ ≫ Φ) :
    (inverseImage w R).map ((projectionInverseImageIso R Φ (q₁ ≫ Φ) q₁ rfl).inv.app 𝓕) ≫
        (projectionInverseImageIso R q₁ q₂ w hw).hom.app ((inverseImage Φ R).obj 𝓕) =
      (projectionInverseImageIso R (q₁ ≫ Φ) (q₂ ≫ Φ) w hw').hom.app 𝓕 ≫
        (projectionInverseImageIso R Φ (q₂ ≫ Φ) q₂ rfl).inv.app 𝓕 := by
  have h := projectionInverseImageIso_paste R Φ (q₁ ≫ Φ) (q₂ ≫ Φ) q₁ w q₂ rfl hw' rfl hw 𝓕
  rw [← Iso.app_inv (projectionInverseImageIso R Φ (q₂ ≫ Φ) q₂ rfl) 𝓕, Iso.eq_comp_inv,
    Iso.app_hom, Category.assoc, ← h, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The coefficient change commutes with cohomology pullback along maps over `Y`. -/
theorem modelCoefficientChange_pullback {q₁ : Y₁ ⟶ Y} {q₂ : Y₂ ⟶ Y} (w : Y₂ ⟶ Y₁)
    (hw : w ≫ q₁ = q₂) (hw' : w ≫ q₁ ≫ Φ = q₂ ≫ Φ) :
    (cohomology Y₁ R n).map (modelCoefficientChange a q₁) ≫ modelCohomologyPullback 𝓖 n w hw =
      modelCohomologyPullback 𝓕 n w hw' ≫
        (cohomology Y₂ R n).map (modelCoefficientChange a q₂) := by
  have hc := coefficient_paste (𝓕 := 𝓕) w hw hw'
  unfold modelCoefficientChange
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
    modelCohomologyPullback_naturality a n w hw, ← Category.assoc, ← Category.assoc]
  congr 1
  unfold modelCohomologyPullback cohomologyPullbackWithCoefficients
  calc
    _ = (cohomologyPullback w R n).app ((inverseImage (q₁ ≫ Φ) R).obj 𝓕) ≫
        (cohomology Y₂ R n).map
          ((inverseImage w R).map ((projectionInverseImageIso R Φ (q₁ ≫ Φ) q₁ rfl).inv.app 𝓕) ≫
            (projectionInverseImageIso R q₁ q₂ w hw).hom.app ((inverseImage Φ R).obj 𝓕)) := by
      rw [CategoryTheory.Functor.map_comp]
      exact cohomologyPullback_naturality_assoc (f := w) (R := R) (q := n) _ _
    _ = _ := by rw [hc, CategoryTheory.Functor.map_comp, Category.assoc]

/-- Mixed pullbacks commute with model cohomology pullbacks around a commuting square. -/
theorem modelMixedPullback_square {p₁ : X₁ ⟶ X} {p₂ : X₂ ⟶ X} {q₁ : Y₁ ⟶ Y} {q₂ : Y₂ ⟶ Y}
    {g₁ : Y₁ ⟶ X₁} {g₂ : Y₂ ⟶ X₂} {u : X₂ ⟶ X₁} {w : Y₂ ⟶ Y₁}
    (hg₁ : g₁ ≫ p₁ = q₁ ≫ Φ) (hg₂ : g₂ ≫ p₂ = q₂ ≫ Φ) (hu : u ≫ p₁ = p₂)
    (hw : w ≫ q₁ = q₂) (e : w ≫ g₁ = g₂ ≫ u) :
    modelMixedPullback a n g₁ hg₁ ≫ modelCohomologyPullback 𝓖 n w hw =
      modelCohomologyPullback 𝓕 n u hu ≫ modelMixedPullback a n g₂ hg₂ := by
  have hw' : w ≫ q₁ ≫ Φ = q₂ ≫ Φ := by rw [← Category.assoc, hw]
  unfold modelMixedPullback
  rw [Category.assoc, modelCoefficientChange_pullback a n w hw hw', ← Category.assoc,
    ← Category.assoc, modelCohomologyPullback_square 𝓕 n hg₁ hu hw' hg₂ e]

end Mixed

private lemma comparison_naturality {C : Type*} [Category* C]
    {A B C₀ D A' B' C₀' D' : C}
    {e₁ : A ≅ B} {e₂ : C₀ ≅ B} {e₃ : C₀ ≅ D}
    {e₁' : A' ≅ B'} {e₂' : C₀' ≅ B'} {e₃' : C₀' ≅ D'}
    {a : A ⟶ A'} (b : B ⟶ B') (c : C₀ ⟶ C₀') {d : D ⟶ D'}
    (h₁ : a ≫ e₁'.hom = e₁.hom ≫ b)
    (h₂ : c ≫ e₂'.hom = e₂.hom ≫ b)
    (h₃ : c ≫ e₃'.hom = e₃.hom ≫ d) :
    a ≫ (e₁' ≪≫ e₂'.symm ≪≫ e₃').hom = (e₁ ≪≫ e₂.symm ≪≫ e₃).hom ≫ d := by
  have h₂' : b ≫ e₂'.inv = e₂.inv ≫ c := by
    apply (cancel_mono e₂'.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h₂,
      Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂', h₃]

section Place

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)

local notation "O" => HeightOneSpectrum.valuationSubringAtPrime F v
local notation "A" => localClosureIntegers v
local notation "tA" => Spec.map (CommRingCat.ofHom (valuationSubringToLocalClosureIntegers v))
local notation "tη" => Spec.map (CommRingCat.ofHom (ValuationSubring.subtype A))
local notation "ts" => Spec.map (CommRingCat.ofHom (residue A))

variable {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of O)) (fY : Y ⟶ Spec (.of O))
  (Φ : Y ⟶ X) (hΦ : Φ ≫ fX = fY)

/-- The map of strictly henselian base changes induced by a morphism of place models. -/
def placeStrictModelMap : placeStrictModel v fY ⟶ placeStrictModel v fX :=
  pullback.map fY tA fX tA Φ (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hΦ]) (by simp)

@[reassoc (attr := simp)]
theorem placeStrictModelMap_fst :
    placeStrictModelMap v fX fY Φ hΦ ≫ pullback.fst fX tA = pullback.fst fY tA ≫ Φ := by
  simp [placeStrictModelMap]

@[reassoc (attr := simp)]
theorem placeStrictModelMap_snd :
    placeStrictModelMap v fX fY Φ hΦ ≫ pullback.snd fX tA = pullback.snd fY tA := by
  simp [placeStrictModelMap]

/-- The map of completed geometric generic fibres induced by a morphism of place models. -/
def placeCompletedGenericFibreMap :
    placeCompletedGenericFibre v fY ⟶ placeCompletedGenericFibre v fX :=
  pullback.map (pullback.snd fY tA) tη (pullback.snd fX tA) tη (placeStrictModelMap v fX fY Φ hΦ)
    (𝟙 _) (𝟙 _) (by simp) (by simp)

@[reassoc (attr := simp)]
theorem placeCompletedGenericFibreMap_fst :
    placeCompletedGenericFibreMap v fX fY Φ hΦ ≫ pullback.fst (pullback.snd fX tA) tη =
      pullback.fst (pullback.snd fY tA) tη ≫ placeStrictModelMap v fX fY Φ hΦ := by
  simp [placeCompletedGenericFibreMap]

@[reassoc (attr := simp)]
theorem placeCompletedGenericFibreMap_snd :
    placeCompletedGenericFibreMap v fX fY Φ hΦ ≫ pullback.snd (pullback.snd fX tA) tη =
      pullback.snd (pullback.snd fY tA) tη := by
  simp [placeCompletedGenericFibreMap]

/-- The map of geometric special fibres induced by a morphism of place models. -/
def placeGeometricSpecialFibreMap :
    placeGeometricSpecialFibre v fY ⟶ placeGeometricSpecialFibre v fX :=
  pullback.map (pullback.snd fY tA) ts (pullback.snd fX tA) ts (placeStrictModelMap v fX fY Φ hΦ)
    (𝟙 _) (𝟙 _) (by simp) (by simp)

@[reassoc (attr := simp)]
theorem placeGeometricSpecialFibreMap_fst :
    placeGeometricSpecialFibreMap v fX fY Φ hΦ ≫ pullback.fst (pullback.snd fX tA) ts =
      pullback.fst (pullback.snd fY tA) ts ≫ placeStrictModelMap v fX fY Φ hΦ := by
  simp [placeGeometricSpecialFibreMap]

@[reassoc (attr := simp)]
theorem placeGeometricSpecialFibreMap_snd :
    placeGeometricSpecialFibreMap v fX fY Φ hΦ ≫ pullback.snd (pullback.snd fX tA) ts =
      pullback.snd (pullback.snd fY tA) ts := by
  simp [placeGeometricSpecialFibreMap]

/-- The special fibre map lies over the morphism of models. -/
@[reassoc]
theorem placeGeometricSpecialFibreMap_over :
    placeGeometricSpecialFibreMap v fX fY Φ hΦ ≫ placeGeometricSpecialProjection v fX =
      placeGeometricSpecialProjection v fY ≫ Φ := by
  simp [placeGeometricSpecialProjection]

variable {Xbar Ybar : Scheme.{u}}
  {pbarX : Xbar ⟶ X} {sbarX : Xbar ⟶ Spec (.of (AlgebraicClosure F))}
  (sqX : IsPullback pbarX sbarX fX (placeGeometricGenericPoint v))
  {pbarY : Ybar ⟶ Y} {sbarY : Ybar ⟶ Spec (.of (AlgebraicClosure F))}
  (sqY : IsPullback pbarY sbarY fY (placeGeometricGenericPoint v))
  (Φbar : Ybar ⟶ Xbar) (hΦp : Φbar ≫ pbarX = pbarY ≫ Φ) (hΦs : Φbar ≫ sbarX = sbarY)

include sqX hΦp hΦs in
private theorem completed_comm
    {c : Spec (.of (AlgebraicClosure (FiniteCompletion F v))) ⟶
      Spec (.of (AlgebraicClosure F))}
    (cX : placeCompletedGenericFibre v fX ⟶ Xbar) (cY : placeCompletedGenericFibre v fY ⟶ Ybar)
    (hX₁ : cX ≫ pbarX = pullback.fst (pullback.snd fX tA) tη ≫ pullback.fst fX tA)
    (hX₂ : cX ≫ sbarX = pullback.snd (pullback.snd fX tA) tη ≫ c)
    (hY₁ : cY ≫ pbarY = pullback.fst (pullback.snd fY tA) tη ≫ pullback.fst fY tA)
    (hY₂ : cY ≫ sbarY = pullback.snd (pullback.snd fY tA) tη ≫ c) :
    cY ≫ Φbar = placeCompletedGenericFibreMap v fX fY Φ hΦ ≫ cX := by
  apply sqX.hom_ext
  · rw [Category.assoc, hΦp, reassoc_of% hY₁, Category.assoc, hX₁,
      placeCompletedGenericFibreMap_fst_assoc, placeStrictModelMap_fst]
  · rw [Category.assoc, hΦs, hY₂, Category.assoc, hX₂, placeCompletedGenericFibreMap_snd_assoc]

variable [Smooth fX] [IsProper fX] [Smooth fY] [IsProper fY] {R : Type u} [CommRing R]
  [HasDerivedCategory.{wX} (ModuleSheaf Xbar R)]
  [HasDerivedCategory.{wY} (ModuleSheaf (placeStrictModel v fX) R)]
  [HasDerivedCategory.{wZ} (ModuleSheaf (placeCompletedGenericFibre v fX) R)]
  [HasDerivedCategory.{wW} (ModuleSheaf (placeGeometricSpecialFibre v fX) R)]
  [HasDerivedCategory.{wX'} (ModuleSheaf Ybar R)]
  [HasDerivedCategory.{wY'} (ModuleSheaf (placeStrictModel v fY) R)]
  [HasDerivedCategory.{wZ'} (ModuleSheaf (placeCompletedGenericFibre v fY) R)]
  [HasDerivedCategory.{wW'} (ModuleSheaf (placeGeometricSpecialFibre v fY) R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
  {𝓕 : ModuleSheaf X R} {𝓖 : ModuleSheaf Y R} (a : (inverseImage Φ R).obj 𝓕 ⟶ 𝓖)
  {N N' : ℕ} (hN₀ : N ≠ 0) (hN'₀ : N' ≠ 0) (hNO : IsUnit (N : O)) (hN'O : IsUnit (N' : O))
  (h𝓕 : IsFiniteLocallyConstantEtaleSheaf 𝓕) (h𝓖 : IsFiniteLocallyConstantEtaleSheaf 𝓖)
  (hN : N • 𝟙 𝓕 = 0) (hN' : N' • 𝟙 𝓖 = 0) (n : ℕ)

include hΦs in
/-- Let `X` and `Y` be smooth and proper over the valuation ring `O` at `v`, and let
`Φ : Y ⟶ X` be a morphism over `O`. Let `X̄` and `Ȳ` be pullbacks of `X` and `Y` to the
geometric generic point `Spec F̄`, and let `Φ̄ : Ȳ ⟶ X̄` commute with the projections to
`X`, `Y` and to `Spec F̄`. Let `𝓕` on `X` and `𝓖` on `Y` be finite locally constant étale
sheaves of `R`-modules killed by nonzero natural numbers `N` and `N'` that are units in
`O`, and let `a : Φ^* 𝓕 ⟶ 𝓖`. Then the place specialization isomorphisms intertwine the
mixed pullback along `Φ̄` with the mixed pullback along the induced map of geometric
special fibres. -/
theorem placeGeometricSpecializationIso_modelNaturality :
    modelMixedPullback a n Φbar hΦp ≫
        (placeGeometricSpecializationIso v fY sqY 𝓖 hN'₀ hN'O h𝓖 hN' n).hom =
      (placeGeometricSpecializationIso v fX sqX 𝓕 hN₀ hNO h𝓕 hN n).hom ≫
        modelMixedPullback a n (placeGeometricSpecialFibreMap v fX fY Φ hΦ)
          (placeGeometricSpecialFibreMap_over v fX fY Φ hΦ) := by
  have hη : placeCompletedGenericFibreMap v fX fY Φ hΦ ≫
      (pullback.fst (pullback.snd fX tA) tη ≫ pullback.fst fX tA) =
        (pullback.fst (pullback.snd fY tA) tη ≫ pullback.fst fY tA) ≫ Φ := by simp
  unfold placeGeometricSpecializationIso
  apply comparison_naturality
    (modelMixedPullback a n (placeCompletedGenericFibreMap v fX fY Φ hΦ) hη)
    (modelMixedPullback a n (placeStrictModelMap v fX fY Φ hΦ)
      (placeStrictModelMap_fst v fX fY Φ hΦ))
  · refine modelMixedPullback_square a n _ _ _ _ ?_
    exact completed_comm v fX fY Φ hΦ sqX Φbar hΦp hΦs _ _
      (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _)
      (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _)
  · refine modelMixedPullback_square a n _ _ rfl rfl ?_
    simp
  · refine modelMixedPullback_square a n _ _ rfl rfl ?_
    simp

end Place

end Langlands.Shimura.PEL.HarrisKottwitz
