import Langlands.Correspondence.Laumon.ArithmeticFourierOriginFibre
import Langlands.Correspondence.Laumon.ArithmeticKummerFourierPunctured
import Langlands.Correspondence.Laumon.ArithmeticKummerVanishing
import WeilConjectures.TraceFormula.OpenClosedTriangle

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Pretriangulated AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "j" => fourierPuncturedInclusion k
local notation "i" => fourierOrigin k
local notation "p" => fourierLineStructure k
local notation "s" => puncturedLineStructure k

omit [Fintype k] in
private theorem puncturedInclusion_comp_structure : j ≫ p = s :=
  Over.OverMorphism.ext rfl

private theorem isIso_puncturedCounit_of_originZero
    (K : Dᵇc((fourierLine k).left)⟦𝐐[ℓ]⟧)
    (h : IsZero ((boundedConstructibleUpperStar 𝐐[ℓ] ℓ i).obj K)) :
    IsIso ((boundedConstructibleLowerShriekUpperStarAdjunction_padicAlgCl ℓ j).counit.app K) := by
  have : IsClosedImmersion (i).left := inferInstanceAs (IsClosedImmersion (affineLine.zero k))
  obtain ⟨δ, hδ⟩ := exists_distTriang_openClosed_boundedConstructible ℓ
    («j» := j) («i» := i) (isCompl_fourierOrigin_punctured k).symm K
  exact (Triangle.isZero₃_iff_isIso₁ _ hδ).1 ((boundedConstructibleLowerStar ℓ i).map_isZero h)

variable (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

local notation "K₀" => boundedConstructibleKummerLine k ℓ n hζ₀
local notation "G₀" => boundedConstructibleGaussLine k ℓ n hζ₀

private theorem isZero_arithmeticFourierKummerOrigin
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)) (hχ : χ ≠ 1) :
    IsZero ((boundedConstructibleUpperStar 𝐐[ℓ] ℓ i).obj
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj ((shiftFunctor _ (1 : ℤ)).obj
        ((boundedConstructibleLowerShriek ℓ j).obj (K₀ χ))))) := by
  let K := K₀ χ
  let J := boundedConstructibleLowerShriek ℓ j
  let F := boundedConstructibleLowerShriek ℓ p
  have e : F.obj ((shiftFunctor _ (1 : ℤ)).obj (J.obj K)) ≅
      (shiftFunctor _ (1 : ℤ)).obj ((boundedConstructibleLowerShriek ℓ s).obj K) :=
    (F.commShiftIso (1 : ℤ)).app (J.obj K) ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso
      ((boundedConstructibleLowerShriekComp_padicAlgCl ℓ j p).symm.app K ≪≫
        eqToIso (congrArg (fun g ↦ (boundedConstructibleLowerShriek ℓ g).obj K)
          (puncturedInclusion_comp_structure k)))
  have hz := isZero_arithmeticKummerCompactCohomology k ℓ n hζ₀ χ hχ
  exact ((shiftFunctor _ (1 : ℤ)).map_isZero ((shiftFunctor _ (1 : ℤ)).map_isZero hz)).of_iso
    (arithmeticFourierOriginFibreIso k ℓ ψ _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e)

set_option maxHeartbeats 650000 in
/-- The Fourier transform of the shifted arithmetic Kummer extension is
the shifted inverse-character extension tensored with the arithmetic Gauss line. -/
def boundedConstructibleKummerFourierIso
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)) (hχ : χ ≠ 1) :
    (boundedConstructibleArithmeticFourier k ℓ ψ).obj ((shiftFunctor _ (1 : ℤ)).obj
      ((boundedConstructibleLowerShriek ℓ j).obj (K₀ χ))) ≅
    (shiftFunctor _ (1 : ℤ)).obj ((boundedConstructibleLowerShriek ℓ j).obj (K₀ χ⁻¹)) ⊗
      (boundedConstructibleUpperStar 𝐐[ℓ] ℓ p).obj (G₀ χ ψ) := by
  let J := boundedConstructibleLowerShriek ℓ j
  let R := boundedConstructibleUpperStar 𝐐[ℓ] ℓ j
  let T := boundedConstructibleUpperStar 𝐐[ℓ] ℓ s
  let P := boundedConstructibleUpperStar 𝐐[ℓ] ℓ p
  let K' := K₀ χ⁻¹
  let G := G₀ χ ψ
  let M := (boundedConstructibleArithmeticFourier k ℓ ψ).obj
    ((shiftFunctor _ (1 : ℤ)).obj (J.obj (K₀ χ)))
  have hM := isZero_arithmeticFourierKummerOrigin k ℓ n hζ₀ χ ψ hχ
  have ht := isIso_puncturedCounit_of_originZero k ℓ M hM
  have eG : T.obj G ≅ R.obj (P.obj G) :=
    eqToIso (congrArg (fun g ↦ (boundedConstructibleUpperStar 𝐐[ℓ] ℓ g).obj G)
      (puncturedInclusion_comp_structure k).symm) ≪≫
      (boundedConstructibleUpperStarComp 𝐐[ℓ] ℓ j p).app G
  exact (@asIso _ _ _ _ _ ht).symm ≪≫
    J.mapIso (arithmeticFourierKummerShiftedPuncturedIso k ℓ n hζ₀ χ ψ ≪≫
      (Iso.refl _ ⊗ᵢ eG)) ≪≫
    (asIso (boundedConstructibleExceptionalProjectionMorphism ℓ j
      ((shiftFunctor _ (1 : ℤ)).obj K') (P.obj G))).symm ≪≫
    ((J.commShiftIso (1 : ℤ)).app K' ⊗ᵢ Iso.refl _)

set_option maxHeartbeats 500000 in
private theorem ambientArithmeticFourier_eq (ψ : AddChar k (PadicAlgCl ℓ)) :
    ambientArithmeticFourier k ℓ ψ =
      (CondensedRing.upperStar 𝐐[ℓ] (fourierFirstProjection k).left).leftDerivedFunctor ⋙
        tensorRight (arithmeticFourierKernel k ℓ ψ).obj ⋙
        rightDerivedLowerShriekOfCompactification 𝐐[ℓ] (fourierProjectionCompactification k) ⋙
        shiftFunctor _ (1 : ℤ) := by
  let b := (affineLine k ↘ Spec (CommRingCat.of k))
  let u₀ := Spec.map (CommRingCat.ofHom (algebraMap k k))
  let T := fun (g : affinePlane k ⟶ Spec (.of k)) ↦
    @condensedFourierTransform 𝐐[ℓ] _ _ k _ _ (Spec (.of k)) (affineLine k) (affineLine k)
      b b ⟨g⟩ (condensedFourierCharacter k ℓ ψ)
      (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k))) (fourierProjectionCompactification k) 1
  have hu₀ : u₀ = 𝟙 (Spec (.of k)) := by simp [u₀]
  have h : affinePlane.fst k ≫ b ≫ u₀ = affinePlane.fst k ≫ b := by rw [hu₀, Category.comp_id]
  have h₁ : ambientArithmeticFourier k ℓ ψ = T (affinePlane.fst k ≫ b ≫ u₀) := by
    unfold ambientArithmeticFourier condensedFieldFourierTransform condensedAffineFourierTransform
    simp only [Fintype.card_punit, Nat.cast_one]
    rfl
  rw [h₁, h]
  dsimp only [T, condensedFourierTransform, arithmeticFourierKernel]
  rfl

set_option maxHeartbeats 650000 in
private def arithmeticFourierObjIso (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦𝐐[ℓ]⟧) :
    ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).obj ≅
      (ambientArithmeticFourier k ℓ ψ).obj K.obj := by
  let f := fourierFirstProjection k
  let g := fourierSecondProjection k
  let c := fourierProjectionCompactification k
  let L := arithmeticFourierKernel k ℓ ψ
  let I := (boundedConstructible (condensedRingObj 𝐐[ℓ] (fourierLine k).left)).ι
  let J := (boundedConstructible (condensedRingObj 𝐐[ℓ] (fourierPlane k).left)).ι
  let N := (boundedConstructibleUpperStar 𝐐[ℓ] ℓ f).obj K
  let P := boundedConstructibleLowerShriekOfCompactification ℓ (f := g) c
  let R := rightDerivedLowerShriekOfCompactification 𝐐[ℓ] c
  let e := (Functor.Monoidal.μIso J N L).symm ≪≫
    ((boundedConstructibleUpperStarCompatibility 𝐐[ℓ] ℓ f).app K ⊗ᵢ Iso.refl L.obj)
  have h := congrArg (fun F ↦ F.obj K.obj) (ambientArithmeticFourier_eq k ℓ ψ).symm
  exact (I.commShiftIso (1 : ℤ)).app (P.obj (N ⊗ L)) ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso
      ((boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ (f := g) c).app (N ⊗ L) ≪≫
        R.mapIso e) ≪≫ eqToIso h

private def puncturedExtensionObjIso
    (K : Dᵇc((fourierPuncturedLine k).left)⟦𝐐[ℓ]⟧) :
    ((boundedConstructibleLowerShriek ℓ j).obj K).obj ≅
      (rightDerivedLowerShriekOfCompactification 𝐐[ℓ]
        (Compactification.ofIsOpenImmersion (puncturedLineInclusion k))).obj K.obj := by
  let c := Compactification.ofIsOpenImmersion (puncturedLineInclusion k)
  let I := (boundedConstructible (condensedRingObj 𝐐[ℓ] (fourierLine k).left)).ι
  exact I.mapIso ((boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ
    (compactificationOverField j) c).app K) ≪≫
    (boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ (f := j) c).app K

private def shiftedPuncturedExtensionObjIso
    (K : Dᵇc((fourierPuncturedLine k).left)⟦𝐐[ℓ]⟧) :
    ((shiftFunctor _ (1 : ℤ)).obj ((boundedConstructibleLowerShriek ℓ j).obj K)).obj ≅
      (shiftFunctor _ (1 : ℤ)).obj
        ((rightDerivedLowerShriekOfCompactification 𝐐[ℓ]
          (Compactification.ofIsOpenImmersion (puncturedLineInclusion k))).obj K.obj) := by
  let I := (boundedConstructible (condensedRingObj 𝐐[ℓ] (fourierLine k).left)).ι
  exact (I.commShiftIso (1 : ℤ)).app ((boundedConstructibleLowerShriek ℓ j).obj K) ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (puncturedExtensionObjIso k ℓ K)

set_option maxHeartbeats 750000 in
/-- The Kummer Fourier comparison in the ambient derived category over the finite field. -/
def arithmeticKummerFourierIso
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)) (hχ : χ ≠ 1) :
    (ambientArithmeticFourier k ℓ ψ).obj ((shiftFunctor _ (1 : ℤ)).obj
        ((rightDerivedLowerShriekOfCompactification 𝐐[ℓ]
          (Compactification.ofIsOpenImmersion (puncturedLineInclusion k))).obj
          ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)))) ≅
      (tensorRight ((CondensedRing.upperStar 𝐐[ℓ]
          (affineLine k ↘ Spec (.of k))).leftDerivedFunctor.obj (gaussLine k ℓ n hζ₀ χ ψ))).obj
        ((shiftFunctor _ (1 : ℤ)).obj
          ((rightDerivedLowerShriekOfCompactification 𝐐[ℓ]
            (Compactification.ofIsOpenImmersion (puncturedLineInclusion k))).obj
            ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ⁻¹)))) := by
  let I := (boundedConstructible (condensedRingObj 𝐐[ℓ] (fourierLine k).left)).ι
  let F := ambientArithmeticFourier k ℓ ψ
  let J := boundedConstructibleLowerShriek ℓ j
  let P := boundedConstructibleUpperStar 𝐐[ℓ] ℓ p
  let G := G₀ χ ψ
  let S := shiftFunctor (Dᵇc((fourierLine k).left)⟦𝐐[ℓ]⟧) (1 : ℤ)
  let eG := (boundedConstructibleUpperStarCompatibility 𝐐[ℓ] ℓ p).app G ≪≫
    (CondensedRing.upperStar 𝐐[ℓ] (p).left).leftDerivedFunctor.mapIso
      (boundedConstructibleGaussLineObjIso k ℓ n hζ₀ χ ψ)
  exact F.mapIso (shiftedPuncturedExtensionObjIso k ℓ (K₀ χ)).symm ≪≫
    (arithmeticFourierObjIso k ℓ ψ (S.obj (J.obj (K₀ χ)))).symm ≪≫
    I.mapIso (boundedConstructibleKummerFourierIso k ℓ n hζ₀ χ ψ hχ) ≪≫
    (Functor.Monoidal.μIso I (S.obj (J.obj (K₀ χ⁻¹))) (P.obj G)).symm ≪≫
    (shiftedPuncturedExtensionObjIso k ℓ (K₀ χ⁻¹) ⊗ᵢ eG)

end Langlands.Henniart.Laumon
