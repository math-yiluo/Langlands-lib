import Langlands.Correspondence.Laumon.ArithmeticGaussLine
import Langlands.Correspondence.Laumon.ArithmeticFourierConstantPunctured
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

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "j" => fourierPuncturedInclusion k
local notation "s" => puncturedLineStructure k
local notation "q" => puncturedPlaneInclusion k
local notation "i" => puncturedProductOpen k
local notation "x" => puncturedProductFirst k
local notation "t" => puncturedProductSecond k
local notation "z" => puncturedProductMultiplication k

private theorem nonempty_iso_puncturedProductKernel (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty ((boundedConstructibleUpperStar 𝐐[ℓ] ℓ i).obj
        ((boundedConstructibleUpperStar 𝐐[ℓ] ℓ q).obj (arithmeticFourierKernel k ℓ ψ)) ≅
      (boundedConstructibleUpperStar 𝐐[ℓ] ℓ z).obj
        (boundedConstructiblePuncturedArtinSchreierLine k ℓ ψ)) := by
  let L := boundedConstructibleArithmeticArtinSchreierLine k ℓ (condensedFourierCharacter k ℓ ψ)
  have sq : CommSq i z (puncturedScaleFirst k) j :=
    ⟨Over.OverMorphism.ext (puncturedProductMul_comp k).symm⟩
  obtain ⟨e⟩ := puncturedPlaneKernelIso k ℓ ψ
  exact ⟨(boundedConstructibleUpperStar 𝐐[ℓ] ℓ i).mapIso e ≪≫
    (boundedConstructiblePullbackSquareComparison 𝐐[ℓ] ℓ sq).symm.app L⟩

variable (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

local notation "K₀" => boundedConstructibleKummerLine k ℓ n hζ₀
local notation "J" => boundedConstructibleUpperStar 𝐐[ℓ] ℓ j
local notation "T" => boundedConstructibleUpperStar 𝐐[ℓ] ℓ s

set_option maxHeartbeats 600000 in
private theorem nonempty_iso_kummerIntegrand_punctured
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty ((boundedConstructibleUpperStar 𝐐[ℓ] ℓ q).obj
      ((boundedConstructibleUpperStar 𝐐[ℓ] ℓ (fourierFirstProjection k)).obj
        ((boundedConstructibleLowerShriek ℓ j).obj (K₀ χ)) ⊗ arithmeticFourierKernel k ℓ ψ) ≅
      (boundedConstructibleLowerShriek ℓ i).obj
        ((boundedConstructibleUpperStar 𝐐[ℓ] ℓ z).obj
          (boundedConstructibleGaussIntegrand k ℓ n hζ₀ χ ψ) ⊗
        (boundedConstructibleUpperStar 𝐐[ℓ] ℓ t).obj (K₀ χ⁻¹))) := by
  let K := K₀ χ
  let K' := K₀ χ⁻¹
  let L := arithmeticFourierKernel k ℓ ψ
  let LU := boundedConstructiblePuncturedArtinSchreierLine k ℓ ψ
  let a := fourierFirstProjection k
  let A := boundedConstructibleUpperStar 𝐐[ℓ] ℓ a
  let Q := boundedConstructibleUpperStar 𝐐[ℓ] ℓ q
  let Z := boundedConstructibleUpperStar 𝐐[ℓ] ℓ z
  let B := boundedConstructibleUpperStar 𝐐[ℓ] ℓ t
  let X := boundedConstructibleUpperStar 𝐐[ℓ] ℓ x
  let I := boundedConstructibleLowerShriek ℓ i
  let H := boundedConstructibleLowerShriek ℓ j
  have sq := isPullback_puncturedProductFst k
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  have e₁ : Q.obj (A.obj (H.obj K)) ≅ I.obj (X.obj K) :=
    (boundedConstructibleUpperStarComp 𝐐[ℓ] ℓ q a).symm.app _ ≪≫
      (asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)).app K
  obtain ⟨eL⟩ := nonempty_iso_puncturedProductKernel k ℓ ψ
  obtain ⟨eK⟩ := nonempty_iso_boundedConstructibleKummerLine_homothety k ℓ n hζ₀ χ
  have e₂ : (Z.obj K ⊗ B.obj K') ⊗ Z.obj LU ≅ Z.obj (K ⊗ LU) ⊗ B.obj K' :=
    (α_ _ _ _) ≪≫ (Iso.refl _ ⊗ᵢ (β_ _ _)) ≪≫ (α_ _ _ _).symm ≪≫
      (Functor.Monoidal.μIso Z K LU ⊗ᵢ Iso.refl _)
  exact ⟨(Functor.Monoidal.μIso Q _ _).symm ≪≫ (e₁ ⊗ᵢ Iso.refl _) ≪≫
    asIso (boundedConstructibleExceptionalProjectionMorphism ℓ i (X.obj K) (Q.obj L)) ≪≫
    I.mapIso ((eK ⊗ᵢ eL) ≪≫ e₂)⟩

set_option maxHeartbeats 700000 in
/-- The Fourier transform of the extension by zero of `Kχ`, restricted to
the punctured dual line, is the inverse Kummer line tensored with the
arithmetic Gauss line. -/
def arithmeticFourierKummerPuncturedIso
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)) :
    (J).obj ((boundedConstructibleArithmeticFourier k ℓ ψ).obj
        ((boundedConstructibleLowerShriek ℓ j).obj (K₀ χ))) ≅
      K₀ χ⁻¹ ⊗ (T).obj (boundedConstructibleGaussLine k ℓ n hζ₀ χ ψ) := by
  let K := K₀ χ
  let K' := K₀ χ⁻¹
  let L := arithmeticFourierKernel k ℓ ψ
  let M := boundedConstructibleGaussIntegrand k ℓ n hζ₀ χ ψ
  let a := fourierFirstProjection k
  let b := fourierSecondProjection k
  let r := puncturedPlaneProjection k
  let C := boundedConstructibleLowerShriekOfCompactification ℓ (f := b)
    (fourierProjectionCompactification k)
  let R := boundedConstructibleLowerShriek ℓ r
  let I := boundedConstructibleLowerShriek ℓ i
  let D := boundedConstructibleLowerShriek ℓ t
  let G' := boundedConstructibleLowerShriekOfCompactification ℓ (f := s)
    (puncturedLineCompactification k)
  let Z := boundedConstructibleUpperStar 𝐐[ℓ] ℓ z
  let B := boundedConstructibleUpperStar 𝐐[ℓ] ℓ t
  let N := (boundedConstructibleUpperStar 𝐐[ℓ] ℓ a).obj
    ((boundedConstructibleLowerShriek ℓ j).obj K) ⊗ L
  have sq₁ := isPullback_puncturedPlaneInclusion k
  have sq₂ := isPullback_puncturedProductMul k
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq₁
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq₂
  let e := Classical.choice (nonempty_iso_kummerIntegrand_punctured k ℓ n hζ₀ χ ψ)
  have e₁ : (J).obj (C.obj N) ≅ R.obj (I.obj (Z.obj M ⊗ B.obj K')) :=
    (J).mapIso ((boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ
      (fourierProjectionCompactification k) (compactificationOverField b)).app N) ≪≫
      (asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq₁)).app N ≪≫ R.mapIso e
  have e₂ : R.obj (I.obj (Z.obj M ⊗ B.obj K')) ≅ K' ⊗ (T).obj (G'.obj M) :=
    (boundedConstructibleLowerShriekComp_padicAlgCl ℓ i r).symm.app _ ≪≫
      (asIso (boundedConstructibleExceptionalProjectionMorphism ℓ t (Z.obj M) K')).symm ≪≫
      ((asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq₂)).symm.app M ⊗ᵢ
        Iso.refl _) ≪≫
      ((T).mapIso ((boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ
        (compactificationOverField s) (puncturedLineCompactification k)).app M) ⊗ᵢ
        Iso.refl _) ≪≫ (β_ _ _)
  let : (tensorLeft K'.obj).CommShift ℤ := DerivedCategory.commShiftTensorLeft _ K'.obj
  exact ((J).commShiftIso (1 : ℤ)).app (C.obj N) ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso (e₁ ≪≫ e₂) ≪≫
    ((tensorLeft K').commShiftIso (1 : ℤ)).symm.app ((T).obj (G'.obj M)) ≪≫
    (Iso.refl _ ⊗ᵢ ((T).commShiftIso (1 : ℤ)).symm.app (G'.obj M))

set_option maxHeartbeats 500000 in
/-- The arithmetic Fourier functor commutes with shift by one. -/
def arithmeticFourierShiftOneIso (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦𝐐[ℓ]⟧) :
    (boundedConstructibleArithmeticFourier k ℓ ψ).obj ((shiftFunctor _ (1 : ℤ)).obj K) ≅
      (shiftFunctor _ (1 : ℤ)).obj ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) := by
  let L := arithmeticFourierKernel k ℓ ψ
  let b := fourierSecondProjection k
  let F := boundedConstructibleUpperStar 𝐐[ℓ] ℓ (fourierFirstProjection k) ⋙
    tensorRight L ⋙ boundedConstructibleLowerShriekOfCompactification ℓ (f := b)
      (fourierProjectionCompactification k)
  let : (tensorRight L.obj).CommShift ℤ := DerivedCategory.commShiftTensorRight _ L.obj
  let : F.CommShift ℤ := by
    dsimp only [F]
    infer_instance
  exact (shiftFunctor _ (1 : ℤ)).mapIso ((F.commShiftIso (1 : ℤ)).app K)

/-- The punctured Fourier comparison for the Kummer line shifted by one. -/
def arithmeticFourierKummerShiftedPuncturedIso
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)) :
    (J).obj ((boundedConstructibleArithmeticFourier k ℓ ψ).obj
        ((shiftFunctor _ (1 : ℤ)).obj ((boundedConstructibleLowerShriek ℓ j).obj (K₀ χ)))) ≅
      (shiftFunctor _ (1 : ℤ)).obj (K₀ χ⁻¹) ⊗
        (T).obj (boundedConstructibleGaussLine k ℓ n hζ₀ χ ψ) := by
  let F := boundedConstructibleArithmeticFourier k ℓ ψ
  let K := (boundedConstructibleLowerShriek ℓ j).obj (K₀ χ)
  let G := (T).obj (boundedConstructibleGaussLine k ℓ n hζ₀ χ ψ)
  let : (tensorRight G.obj).CommShift ℤ := DerivedCategory.commShiftTensorRight _ G.obj
  exact (J).mapIso (arithmeticFourierShiftOneIso k ℓ ψ K) ≪≫
    ((J).commShiftIso (1 : ℤ)).app (F.obj K) ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (arithmeticFourierKummerPuncturedIso k ℓ n hζ₀ χ ψ) ≪≫
    ((tensorRight G).commShiftIso (1 : ℤ)).symm.app (K₀ χ⁻¹)

end Langlands.Henniart.Laumon
