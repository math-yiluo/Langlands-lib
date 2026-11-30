import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TameFourierInputs
import Langlands.Correspondence.Laumon.KummerLineConstructible
import Langlands.Correspondence.Laumon.BoundaryVanishingClean

/-!
# Reduction of the Kummer, Gauss and Fourier formulas to their inputs

This module proves `KummerGaussFourierReductionStatement` (`kummerGaussFourierReduction`).
`KummerGaussFourierStatement` follows from the five inputs stated in
`Langlands.Correspondence.Laumon.TameFourierInputs`:

* the bounded constructibility of `K_χ` and `K_{χ⁻¹}` is `boundedConstructible_kummerLine`,
  which needs no input;
* the cleanliness `Rj_* K_χ ≅ j_! K_χ` follows from the boundary vanishing
  `KummerLineBoundaryVanishingStatement` by
  `nonempty_rightDerivedLowerStar_iso_lowerShriek_of_isZero`. Here the origin of the affine line
  and the punctured line are complementary (`isCompl_range_affineLineZero_puncturedLineInclusion`);
* the Gauss rank, the transform of `j_! K_χ[1]` and the punctual and constant formulas are the
  remaining inputs.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- The origin `0 : Spec k ⟶ A` and the punctured line `𝔾_m = A ∖ {0} ↪ A` have complementary
images: the zero section is the zero locus of the coordinate, and `𝔾_m` is the basic open where
the coordinate is invertible. -/
theorem isCompl_range_affineLineZero_puncturedLineInclusion (k : Type u) [Field k] :
    IsCompl (Set.range (affineLine.zero k).base)
      (Set.range (puncturedLineInclusion k).base) := by
  have h₁ : Set.range (affineLine.zero k).base =
      ((affineLine k).basicOpen (lineCoordinate k) : Set (affineLine k))ᶜ := by
    change Set.range (AffineSpace.zeroSection PUnit.{u + 1} (Spec (.of k))) = _
    rw [AffineSpace.range_zeroSection]
    ext y
    exact ⟨fun h ↦ h PUnit.unit, fun h _ ↦ h⟩
  have h₂ : Set.range (puncturedLineInclusion k).base =
      ((affineLine k).basicOpen (lineCoordinate k) : Set (affineLine k)) :=
    Scheme.Opens.range_ι _
  rw [h₁, h₂]
  exact isCompl_compl.symm

/-- **Reduction of the Kummer, Gauss and Fourier formulas to their inputs.** -/
theorem kummerGaussFourierReduction : KummerGaussFourierReductionStatement.{u} := by
  intro hV hG hF hP hC k _ _ ℓ _ _ n _ ζ₀ hζ₀ χ ψ hψ
  refine ⟨fun hχ ↦ ⟨boundedConstructible_kummerLine k ℓ n hζ₀ χ,
    boundedConstructible_kummerLine k ℓ n hζ₀ χ⁻¹, ?_, hG k ℓ n ζ₀ hζ₀ χ ψ hψ hχ,
    hF k ℓ n ζ₀ hζ₀ χ ψ hψ hχ⟩, hP k ℓ ψ hψ, hC k ℓ ψ hψ⟩
  exact nonempty_rightDerivedLowerStar_iso_lowerShriek_of_isZero _ (puncturedLineInclusion k)
    (affineLine.zero k) (isCompl_range_affineLineZero_puncturedLineInclusion k) _
    (hV k ℓ n ζ₀ hζ₀ χ hχ)

end Langlands.Henniart.Laumon
