import Langlands.Correspondence.Laumon.ArithmeticArtinSchreierVanishing
import Langlands.Correspondence.Laumon.ArithmeticKummerHomothety
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierPullback

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Specₖ" => Spec (CommRingCat.of k)
local notation "U" => fourierPuncturedLine k
local notation "j" => fourierPuncturedInclusion k
local notation "s" => puncturedLineStructure k

/-- The restriction of the affine Artin–Schreier line to the punctured line. -/
def boundedConstructiblePuncturedArtinSchreierLine
    (ψ : AddChar k (PadicAlgCl ℓ)) :
    (boundedConstructible (condensedRingObj 𝐐[ℓ] (U).left)).FullSubcategory :=
  (boundedConstructibleUpperStar 𝐐[ℓ] ℓ j).obj
    (boundedConstructibleArithmeticArtinSchreierLine k ℓ (condensedFourierCharacter k ℓ ψ))

def boundedConstructiblePuncturedArtinSchreierLineObjIso
    (ψ : AddChar k (PadicAlgCl ℓ)) :
    (boundedConstructiblePuncturedArtinSchreierLine k ℓ ψ).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj (puncturedArtinSchreierLine k ℓ ψ) := by
  let L := boundedConstructibleArithmeticArtinSchreierLine k ℓ (condensedFourierCharacter k ℓ ψ)
  let : (U).left.Over Specₖ := ⟨(U).hom⟩
  let : (affineLine k).Over Specₖ := ⟨(fourierLine k).hom⟩
  have : (j).left.IsOver Specₖ := ⟨(j).w⟩
  let e := Classical.choice (nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback 𝐐[ℓ] k
    (j).left (condensedFourierCharacter k ℓ ψ) (lineCoordinate k))
  exact (boundedConstructibleUpperStarCompatibility 𝐐[ℓ] ℓ j).app L ≪≫
    (CondensedRing.upperStar 𝐐[ℓ] (j).left).leftDerivedFunctor.mapIso
      ((DerivedCategory.singleFunctor _ 0).mapIso
        (artinSchreierCoordIso 𝐐[ℓ] k (condensedFourierCharacter k ℓ ψ)).symm) ≪≫ e

variable (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

/-- The integrand for the arithmetic Gauss line, before compact integration. -/
def boundedConstructibleGaussIntegrand
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)) :
    (boundedConstructible (condensedRingObj 𝐐[ℓ] (U).left)).FullSubcategory :=
  boundedConstructibleKummerLine k ℓ n hζ₀ χ ⊗
    boundedConstructiblePuncturedArtinSchreierLine k ℓ ψ

/-- The arithmetic Gauss line in bounded constructible complexes. -/
def boundedConstructibleGaussLine
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)) :
    (boundedConstructible (condensedRingObj 𝐐[ℓ] (fourierBase k).left)).FullSubcategory :=
  (shiftFunctor _ (1 : ℤ)).obj
    ((boundedConstructibleLowerShriekOfCompactification ℓ (f := s)
      (puncturedLineCompactification k)).obj (boundedConstructibleGaussIntegrand k ℓ n hζ₀ χ ψ))

def boundedConstructibleGaussLineObjIso
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)) :
    (boundedConstructibleGaussLine k ℓ n hζ₀ χ ψ).obj ≅ gaussLine k ℓ n hζ₀ χ ψ := by
  let c := puncturedLineCompactification k
  let K := boundedConstructibleGaussIntegrand k ℓ n hζ₀ χ ψ
  let I := (boundedConstructible (condensedRingObj 𝐐[ℓ] (fourierBase k).left)).ι
  have e := (boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ (f := s) c).app K
  exact (I.commShiftIso (1 : ℤ)).app _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso (e ≪≫
    (rightDerivedLowerShriekOfCompactification 𝐐[ℓ] c).mapIso
      (tensorIso (Iso.refl _) (boundedConstructiblePuncturedArtinSchreierLineObjIso k ℓ ψ)))

end Langlands.Henniart.Laumon
