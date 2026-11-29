import Langlands.Correspondence.Laumon.ArithmeticArtinSchreierVanishing
import Langlands.Correspondence.Laumon.ArithmeticFourierPuncturedPlane
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierPullback

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

local notation "Specₖ" => Spec (CommRingCat.of k)
local notation "A" => affineLine k
local notation "U" => Scheme.Opens.toScheme (Scheme.basicOpen (affineLine k) (lineCoordinate k))
local notation "p" => (A ↘ Specₖ)
local notation "Q" => puncturedPlane k
local notation "v" => puncturedPlaneFirst k

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

set_option maxHeartbeats 400000 in
theorem puncturedPlaneKernelIso (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty ((boundedConstructibleUpperStar 𝐐[ℓ] ℓ (puncturedPlaneInclusion k)).obj
      (arithmeticFourierKernel k ℓ ψ) ≅
        (boundedConstructibleUpperStar 𝐐[ℓ] ℓ (puncturedScaleFirst k)).obj
          (boundedConstructibleArithmeticArtinSchreierLine k ℓ (condensedFourierCharacter k ℓ ψ))) := by
  let : (Q).Over Specₖ := ⟨(puncturedPlaneOver k).hom⟩
  let : (affinePlane k).Over Specₖ := ⟨affinePlane.fst k ≫ p⟩
  have : (puncturedPlaneMap k).IsOver Specₖ := ⟨puncturedPlaneMap_over k⟩
  have : ((puncturedScaleIso k).hom ≫ v).IsOver Specₖ := ⟨puncturedScaleFirst_over k⟩
  let χ := condensedFourierCharacter k ℓ ψ
  obtain ⟨e₁⟩ := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback 𝐐[ℓ] k
    (puncturedPlaneMap k) χ (AffineSpace.stdPairing PUnit.{u + 1} Specₖ)
  obtain ⟨e₂⟩ := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback 𝐐[ℓ] k
    ((puncturedScaleIso k).hom ≫ v) χ (lineCoordinate k)
  rw [puncturedPlaneMap_appTop_stdPairing] at e₁
  let e₃ := (CondensedRing.upperStar 𝐐[ℓ] ((puncturedScaleIso k).hom ≫ v)).leftDerivedFunctor.mapIso
    ((DerivedCategory.singleFunctor _ 0).mapIso (artinSchreierCoordIso 𝐐[ℓ] k χ))
  let e₄ := (boundedConstructibleUpperStarCompatibility 𝐐[ℓ] ℓ
    (puncturedPlaneInclusion k)).app (arithmeticFourierKernel k ℓ ψ)
  let e₅ := (boundedConstructibleUpperStarCompatibility 𝐐[ℓ] ℓ
    (puncturedScaleFirst k)).app (boundedConstructibleArithmeticArtinSchreierLine k ℓ χ)
  exact ⟨(ObjectProperty.fullyFaithfulι _).preimageIso (e₄ ≪≫ e₁ ≪≫ e₂.symm ≪≫ e₃ ≪≫ e₅.symm)⟩

set_option maxHeartbeats 600000 in
/-- The arithmetic Fourier transform of the constant unit vanishes on the punctured dual line. -/
theorem isZero_arithmeticFourier_constant_punctured (ψ : AddChar k (PadicAlgCl ℓ))
    (hψ : ψ ≠ 1) :
    IsZero ((boundedConstructibleUpperStar 𝐐[ℓ] ℓ (fourierPuncturedInclusion k)).obj
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (𝟙_ _))) := by
  let L := arithmeticFourierKernel k ℓ ψ
  let L₀ := boundedConstructibleArithmeticArtinSchreierLine k ℓ (condensedFourierCharacter k ℓ ψ)
  let p₁ := fourierFirstProjection k
  let p₂ := fourierSecondProjection k
  let J := boundedConstructibleUpperStar 𝐐[ℓ] ℓ (fourierPuncturedInclusion k)
  let T := boundedConstructibleUpperStar 𝐐[ℓ] ℓ (puncturedLineStructure k)
  let S := boundedConstructibleLowerShriek ℓ (puncturedPlaneProjection k)
  let P := boundedConstructibleLowerShriekOfCompactification ℓ (f := p₂)
    (fourierProjectionCompactification k)
  let K := (boundedConstructibleUpperStar 𝐐[ℓ] ℓ p₁).obj (𝟙_ _) ⊗ L
  let C := (boundedConstructibleLowerShriek ℓ (fourierLineStructure k)).obj L₀
  have hd : K ≅ L := ((Functor.Monoidal.εIso
    (boundedConstructibleUpperStar 𝐐[ℓ] ℓ p₁)).symm ⊗ᵢ Iso.refl L) ≪≫ (λ_ L)
  have sq₁ := isPullback_puncturedPlaneInclusion k
  have sq₂ := isPullback_puncturedScaleFirst k
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq₁
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq₂
  obtain ⟨e₀⟩ := puncturedPlaneKernelIso k ℓ ψ
  have e : J.obj (P.obj K) ≅ T.obj C :=
    J.mapIso (P.mapIso hd) ≪≫
      J.mapIso ((boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ
        (fourierProjectionCompactification k) (compactificationOverField p₂)).app L) ≪≫
      (asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq₁)).app L ≪≫
      S.mapIso e₀ ≪≫
      (asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq₂)).symm.app L₀
  have hz : IsZero C := isZero_arithmeticArtinSchreierCompactCohomology k ℓ ψ hψ
  exact ((shiftFunctor _ (1 : ℤ)).map_isZero (T.map_isZero hz)).of_iso
    ((J.commShiftIso (1 : ℤ)).app (P.obj K) ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e)

end Langlands.Henniart.Laumon
