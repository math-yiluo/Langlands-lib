import Langlands.Correspondence.Laumon.ArithmeticFourierConstantFormula
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierLisse
import WeilConjectures.AlgebraicGeometry.Lisse.Finite.LisseFiniteHomLift
import WeilConjectures.PoincareDuality.ProjectionFormula
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleMonoidalShift

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

variable (k : Type u) [Field k]

local notation "Specₖ" => Spec (CommRingCat.of k)
local notation "A" => fourierLine k
local notation "D" => fourierPlane k
local notation "a" => fourierFirstProjection k
local notation "b" => fourierSecondProjection k
local notation "p" => fourierLineStructure k
local notation "i" => fourierOrigin k

private def translateOne : A ≅ A where
  hom := Over.homMk (affineLine.translation k 1)
    (inferInstance : (affineLine.translation k 1).IsOver Specₖ).comp_over
  inv := Over.homMk (affineLine.translation k (-1))
    (inferInstance : (affineLine.translation k (-1)).IsOver Specₖ).comp_over
  hom_inv_id := Over.OverMorphism.ext (affineLine.translation_comp_translation_neg k 1)
  inv_hom_id := Over.OverMorphism.ext (affineLine.translation_neg_comp_translation k 1)

local notation "σ" => Iso.hom (translateOne k)

/-- The translated point above the origin under `x ↦ x + 1`. -/
def fourierNegativeOnePoint : fourierBase k ⟶ A := i ≫ (translateOne k).inv

private theorem isPullback_translateOne_origin :
    IsPullback (𝟙 (fourierBase k)) (fourierNegativeOnePoint k) i σ :=
  IsPullback.of_horiz_isIso ⟨by simp [fourierNegativeOnePoint]⟩

private def translatedSwapHom : (D).left ⟶ (D).left :=
  pullback.lift (b).left ((a).left ≫ (σ).left) (by
    change (b).left ≫ (A).hom = ((a).left ≫ (σ).left) ≫ (A).hom
    rw [Category.assoc, (σ).w, (b).w, (a).w])

private theorem translatedSwapHom_fst : translatedSwapHom k ≫ (a).left = (b).left :=
  pullback.lift_fst _ _ _

private theorem translatedSwapHom_snd :
    translatedSwapHom k ≫ (b).left = (a).left ≫ (σ).left :=
  pullback.lift_snd _ _ _

private def translatedSwap : D ⟶ D :=
  Over.homMk (translatedSwapHom k) <|
    show translatedSwapHom k ≫ (a).left ≫ (A).hom = (D).hom by
      rw [← Category.assoc, translatedSwapHom_fst, (b).w]

private theorem isPullback_translatedSwap :
    IsPullback (translatedSwap k) a b σ := by
  apply IsPullback.of_map (Over.forget Specₖ) (Over.OverMorphism.ext (translatedSwapHom_snd k))
  change IsPullback (translatedSwapHom k) (a).left (b).left (σ).left
  have h : IsPullback (translatedSwapHom k ≫ (a).left) (a).left
      (A).hom ((σ).left ≫ (A).hom) := by
    rw [translatedSwapHom_fst, (σ).w]
    exact (IsPullback.of_hasPullback (A).hom (A).hom).flip
  exact h.of_right (translatedSwapHom_snd k) (IsPullback.of_hasPullback (A).hom (A).hom)

private theorem translation_appTop_coord (t : k) :
    (affineLine.translation k t).appTop (lineCoordinate k) =
      lineCoordinate k + (affineLine k ↘ Specₖ).appTop ((Scheme.ΓSpecIso (.of k)).inv.hom t) :=
  AffineSpace.translation_appTop_coord _ _

theorem fourierNegativeOnePoint_appTop_coord :
    (fourierNegativeOnePoint k).left.appTop (lineCoordinate k) =
      (Scheme.ΓSpecIso (.of k)).inv.hom (-1) := by
  change (affineLine.zero k ≫ affineLine.translation k (-1)).appTop (lineCoordinate k) = _
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, translation_appTop_coord, map_add]
  have h : (affineLine.zero k).appTop (lineCoordinate k) = 0 :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  rw [h, zero_add, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  change (affineLine.zero k ≫ affineLine k ↘ Specₖ).appTop _ = _
  rw [affineLine.zero_over, Scheme.Hom.id_appTop, CommRingCat.id_apply]

private abbrev fourierPairing : Γ((D).left, ⊤) :=
  AffineSpace.stdPairing PUnit.{u + 1} Specₖ

private theorem translatedSwap_appTop_pairing :
    (translatedSwap k).left.appTop (fourierPairing k) =
      fourierPairing k + (b).left.appTop (lineCoordinate k) := by
  let c : Γ((A).left, ⊤) := lineCoordinate k
  simp only [fourierPairing, AffineSpace.stdPairing, Finset.univ_unique, Finset.sum_singleton]
  change (translatedSwapHom k).appTop
    ((a).left.appTop c * (b).left.appTop c) =
      (a).left.appTop c * (b).left.appTop c + (b).left.appTop c
  rw [map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, translatedSwapHom_fst,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, translatedSwapHom_snd,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have ht : (σ).left.appTop c = c + 1 := by
    change (affineLine.translation k 1).appTop (lineCoordinate k) = lineCoordinate k + 1
    rw [translation_appTop_coord, map_one, map_one]
  rw [ht, map_add, map_one, mul_add, mul_one]
  rw [mul_comm ((b).left.appTop c)]

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
theorem condensedFourierCharacter_ne_one (hψ : ψ ≠ 1) :
    condensedFourierCharacter.{u} k ℓ ψ ≠ 1 := by
  let : Nontrivial (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) := by
    refine ⟨0, 1, ?_⟩
    intro h
    apply Profinite.PadicAlgCl.one_ne_zero_end_regular ℓ
    simpa only [map_zero, map_one] using
      (congrArg (Mod.regularEndRingHom (R := Profinite.padicAlgClRingObj.{u} ℓ)) h).symm
  intro h
  apply hψ
  refine AddChar.eq_one_iff.mpr fun x ↦ ?_
  apply (Profinite.PadicAlgCl.constRingHom.{u} ℓ).injective
  rw [map_one]
  exact (AddChar.eq_one_iff.mp h) x

/-- The affine Artin–Schreier line used as a compact cohomology twist. -/
abbrev arithmeticFourierLineTwist :=
  boundedConstructibleArithmeticArtinSchreierLine k ℓ (condensedFourierCharacter k ℓ ψ)

local notation "L" => arithmeticFourierLineTwist k ℓ ψ
local notation "Q" => arithmeticFourierKernel k ℓ ψ
local notation "F" => boundedConstructibleArithmeticFourier k ℓ ψ
local notation "P" => boundedConstructibleLowerShriek ℓ p

set_option maxHeartbeats 650000 in
private theorem nonempty_iso_translatedKernel (hψ : ψ ≠ 1) :
    Nonempty (Q ⊗ (boundedConstructibleUpperStar 𝐐[ℓ] ℓ b).obj L ≅
      (boundedConstructibleUpperStar 𝐐[ℓ] ℓ (translatedSwap k)).obj Q) := by
  let c : Γ((A).left, ⊤) := lineCoordinate k
  let : (D).left.Over Specₖ := ⟨(D).hom⟩
  let : (A).left.Over Specₖ := ⟨(A).hom⟩
  let : (b).left.IsOver Specₖ := ⟨(b).w⟩
  let g := translatedSwap k
  let : g.left.IsOver Specₖ := ⟨g.w⟩
  let χ := condensedFourierCharacter k ℓ ψ
  let φ := fourierPairing k
  let U := (boundedConstructible (condensedRingObj 𝐐[ℓ] (D).left)).ι
  let R := CondensedRing.upperStar 𝐐[ℓ] (b).left
  let M := fun f ↦ condensedArtinSchreierSheafOf 𝐐[ℓ] k (D).left χ f
  let S := DerivedCategory.singleFunctor
    (Mod (Sheaf (Scheme.ProEt.topology (D).left) Ab.{u + 1}) (condensedRingObj 𝐐[ℓ] (D).left)) 0
  have e₀ : (Q).obj ≅ S.obj (M φ) := Iso.refl _
  obtain ⟨eb⟩ := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback 𝐐[ℓ] k (b).left χ c
  obtain ⟨eg⟩ := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback 𝐐[ℓ] k g.left χ φ
  have hχ := condensedFourierCharacter_ne_one k ℓ ψ hψ
  have hfree := ((condensedArtinSchreierSheafOf_lisse_local_model k ℓ (D).left χ hχ φ).1).isLocallyFree
  obtain ⟨em⟩ := condensedArtinSchreierSheafOf_tensor_addition k ℓ (D).left χ hχ φ ((b).left.appTop c)
  let e₁ := (boundedConstructibleUpperStarCompatibility 𝐐[ℓ] ℓ b).app L ≪≫
    R.leftDerivedFunctor.mapIso ((DerivedCategory.singleFunctor _ 0).mapIso
      (artinSchreierCoordIso 𝐐[ℓ] k χ).symm) ≪≫ eb
  have e₂ : M (φ + (b).left.appTop c) ≅ M (g.left.appTop φ) :=
    eqToIso (congrArg M (translatedSwap_appTop_pairing k).symm)
  let e₃ := (boundedConstructibleUpperStarCompatibility 𝐐[ℓ] ℓ g).app Q
  exact ⟨(ObjectProperty.fullyFaithfulι _).preimageIso
    ((Functor.Monoidal.μIso U _ _).symm ≪≫ (e₀ ⊗ᵢ e₁) ≪≫
      hfree.singleFunctorTensorObjIso _ 0 ≪≫ S.mapIso (em ≪≫ e₂) ≪≫ eg.symm ≪≫
      (CondensedRing.upperStar 𝐐[ℓ] g.left).leftDerivedFunctor.mapIso e₀.symm ≪≫ e₃.symm)⟩

set_option maxHeartbeats 650000 in
private theorem nonempty_iso_shiftedFirstProjectionKernel (hψ : ψ ≠ 1) :
    Nonempty ((shiftFunctor _ (1 : ℤ)).obj ((boundedConstructibleLowerShriek ℓ a).obj
        (Q ⊗ (boundedConstructibleUpperStar 𝐐[ℓ] ℓ b).obj L)) ≅
      (boundedConstructibleLowerShriek ℓ (fourierNegativeOnePoint k)).obj
        (boundedConstructibleTateTwist ℓ (fourierBase k) (-1) (-1))) := by
  let c := fourierProjectionCompactification k
  let C := boundedConstructibleLowerShriekOfCompactification ℓ (f := b) c
  let T := boundedConstructibleUpperStar 𝐐[ℓ] ℓ σ
  let E := boundedConstructibleTateTwist ℓ (fourierBase k) (-1) (-1)
  let K := (boundedConstructibleUpperStar 𝐐[ℓ] ℓ a).obj (𝟙_ _) ⊗ Q
  have eU : K ≅ Q :=
    ((Functor.Monoidal.εIso (boundedConstructibleUpperStar 𝐐[ℓ] ℓ a)).symm ⊗ᵢ Iso.refl Q) ≪≫
      (λ_ Q)
  have sq := isPullback_translatedSwap k
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  obtain ⟨e⟩ := nonempty_iso_translatedKernel k ℓ ψ hψ
  have e₁ : (boundedConstructibleLowerShriek ℓ a).obj
      (Q ⊗ (boundedConstructibleUpperStar 𝐐[ℓ] ℓ b).obj L) ≅ T.obj (C.obj K) :=
    (boundedConstructibleLowerShriek ℓ a).mapIso e ≪≫
      ((asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)).app Q).symm ≪≫
      T.mapIso ((boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ c
        (compactificationOverField b)).symm.app Q ≪≫ C.mapIso eU.symm)
  have sq₀ := isPullback_translateOne_origin k
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq₀
  have e₀ : (boundedConstructibleLowerStarOfIsProper ℓ i).obj E ≅
      (boundedConstructibleLowerShriek ℓ i).obj E :=
    (ObjectProperty.fullyFaithfulι _).preimageIso
      ((boundedConstructibleLowerStarOfIsProperCompatibility ℓ i).app E ≪≫
        ((boundedConstructibleLowerStarCompatibility ℓ i).app E).symm) ≪≫
      ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ i).app E).symm
  obtain ⟨eF⟩ := arithmeticFourier_constant k ℓ ψ hψ
  exact ⟨(shiftFunctor _ (1 : ℤ)).mapIso e₁ ≪≫ ((T.commShiftIso (1 : ℤ)).app (C.obj K)).symm ≪≫
    T.mapIso (eF ≪≫ e₀) ≪≫ (asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq₀)).app E ≪≫
    (boundedConstructibleLowerShriek ℓ (fourierNegativeOnePoint k)).mapIso
      ((boundedConstructibleUpperStarId 𝐐[ℓ] ℓ (fourierBase k)).app E)⟩

/-- Compact integration on the affine line after tensoring with `Lψ`, with shift by one. -/
def arithmeticFourierTwistedCompactCohomology :
    Dᵇc((A).left)⟦𝐐[ℓ]⟧ ⥤ Dᵇc((fourierBase k).left)⟦𝐐[ℓ]⟧ :=
  tensorRight L ⋙ P ⋙ shiftFunctor _ (1 : ℤ)

set_option maxHeartbeats 900000 in
/-- For a nontrivial additive character `ψ`, compact cohomology of the transform
twisted by `Lψ` and shifted by one is the `(-1)` Tate twist of the restriction of
the input to the point `-1`. -/
def arithmeticFourierTwistedCompactIso
    (hψ : ψ ≠ 1) (K : Dᵇc((A).left)⟦𝐐[ℓ]⟧) :
    (arithmeticFourierTwistedCompactCohomology k ℓ ψ).obj ((F).obj K) ≅
      (boundedConstructibleUpperStar 𝐐[ℓ] ℓ (fourierNegativeOnePoint k)).obj K ⊗
        boundedConstructibleTateTwist ℓ (fourierBase k) (-1) 0 := by
  let c := fourierProjectionCompactification k
  let C := boundedConstructibleLowerShriekOfCompactification ℓ (f := b) c
  let A₁ := boundedConstructibleLowerShriek ℓ a
  let T₁ := boundedConstructibleUpperStar 𝐐[ℓ] ℓ a
  let T₂ := boundedConstructibleUpperStar 𝐐[ℓ] ℓ b
  let r := fourierNegativeOnePoint k
  let R := boundedConstructibleUpperStar 𝐐[ℓ] ℓ r
  let S := shiftFunctor (Dᵇc((fourierBase k).left)⟦𝐐[ℓ]⟧) (1 : ℤ)
  let E := boundedConstructibleTateTwist ℓ (fourierBase k) (-1) (-1)
  let E₀ := boundedConstructibleTateTwist ℓ (fourierBase k) (-1) 0
  let N := T₁.obj K ⊗ Q
  let M := Q ⊗ T₂.obj L
  let W := K ⊗ A₁.obj M
  let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  let e_b := @asIso _ _ _ _ _ (isIso_boundedConstructibleExceptionalProjectionMorphism ℓ b N L)
  let e_a := @asIso _ _ _ _ _ (isIso_boundedConstructibleExceptionalProjectionMorphism ℓ a M K)
  let e_r := @asIso _ _ _ _ _ (isIso_boundedConstructibleExceptionalProjectionMorphism ℓ r E K)
  have eq₁ : b ≫ p = a ≫ p := Over.OverMorphism.ext ((b).w.trans (a).w.symm)
  have eq₂ : r ≫ p = 𝟙 (fourierBase k) := Over.OverMorphism.ext r.w
  have e₁ : (P).obj (C.obj N ⊗ L) ≅ (P).obj W :=
    (P).mapIso (((boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ c
      (compactificationOverField b)).app N ⊗ᵢ Iso.refl L) ≪≫ e_b) ≪≫
    (boundedConstructibleLowerShriekComp_padicAlgCl ℓ b p).symm.app (N ⊗ T₂.obj L) ≪≫
    (eqToIso (congrArg (boundedConstructibleLowerShriek ℓ) eq₁)).app (N ⊗ T₂.obj L) ≪≫
    (boundedConstructibleLowerShriekComp_padicAlgCl ℓ a p).app (N ⊗ T₂.obj L) ≪≫
    (P).mapIso (A₁.mapIso ((α_ _ _ _) ≪≫ (β_ _ _)) ≪≫ e_a.symm ≪≫ (β_ _ _))
  let eM := Classical.choice (nonempty_iso_shiftedFirstProjectionKernel k ℓ ψ hψ)
  let : (tensorRight (L).obj).CommShift ℤ := DerivedCategory.commShiftTensorRight _ (L).obj
  let : (tensorLeft K.obj).CommShift ℤ := DerivedCategory.commShiftTensorLeft _ K.obj
  let : (tensorLeft (R.obj K).obj).CommShift ℤ :=
    DerivedCategory.commShiftTensorLeft _ (R.obj K).obj
  have e₂ : S.obj ((P).obj W) ≅ R.obj K ⊗ E :=
    (((P).commShiftIso (1 : ℤ)).app W).symm ≪≫
    (P).mapIso (((tensorLeft K).commShiftIso (1 : ℤ)).symm.app (A₁.obj M) ≪≫
      (Iso.refl K ⊗ᵢ eM) ≪≫ (β_ _ _) ≪≫ e_r) ≪≫
    (boundedConstructibleLowerShriekComp_padicAlgCl ℓ r p).symm.app (E ⊗ R.obj K) ≪≫
    (eqToIso (congrArg (boundedConstructibleLowerShriek ℓ) eq₂)).app (E ⊗ R.obj K) ≪≫
    (boundedConstructibleLowerShriekId ℓ (fourierBase k)).app (E ⊗ R.obj K) ≪≫ (β_ _ _)
  have e₃ : S.obj E ≅ E₀ :=
    S.mapIso (boundedConstructibleTateTwistShiftIso ℓ (fourierBase k) (-1) (-1)) ≪≫
      (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by norm_num)).app E₀
  exact S.mapIso ((P).mapIso (((tensorRight L).commShiftIso (1 : ℤ)).app (C.obj N)) ≪≫
      ((P).commShiftIso (1 : ℤ)).app (C.obj N ⊗ L) ≪≫ S.mapIso e₁ ≪≫ e₂) ≪≫
    ((tensorLeft (R.obj K)).commShiftIso (1 : ℤ)).symm.app E ≪≫ (Iso.refl _ ⊗ᵢ e₃)

end Langlands.Henniart.Laumon
