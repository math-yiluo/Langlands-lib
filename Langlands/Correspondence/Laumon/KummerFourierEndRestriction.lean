import Langlands.Correspondence.Laumon.ArithmeticKummerFourierFormula
import Langlands.Correspondence.Laumon.EndKummerRestriction
import Langlands.AlgebraicGeometry.ProEtaleZeroExtensionProjection
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Mate.MateOpenRestrictionMaps

/-!
# Restricting the Fourier transform of a Kummer line to a punctured end

The arithmetic Fourier transform of the shifted extension by zero of a
nontrivial Kummer line restricts to a shifted Kummer–Gauss complex on the
punctured end. The inverse character in the global Fourier formula is
expressed in the uniformizer of the chosen end.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

set_option quotPrecheck false

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "j" => puncturedLineInclusion k
local notation "J" => rightDerivedLowerShriekOfCompactification Λ (Compactification.ofIsOpenImmersion j)

/-- Pulling the extension by zero from the multiplicative group to a punctured end gives the pullback along its factorization through the multiplicative group. -/
def puncturedEndExtensionIso (e : FourierEnd)
    (M : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (gmOpen k)) Ab.{u + 1})
      (condensedRingObj Λ (gmOpen k)))) :
    L((puncturedEndToLine k e)^*⟦Λ⟧).obj ((J).obj M) ≅
      L((puncturedEndToGm k e)^*⟦Λ⟧).obj M := by
  have hg : puncturedEndToGm k e ≫ j = puncturedEndToLine k e :=
    IsOpenImmersion.lift_fac _ _ _
  exact (leftDerivedUpperStarCompOfEq Λ hg).app _ ≪≫
    L((puncturedEndToGm k e)^*⟦Λ⟧).mapIso
      (L((j)^*⟦Λ⟧).mapIso ((mateOpenTrivialLowerShriek Λ j).app M) ≪≫
        (Langlands.ProEtale.openImmersionUnitIso Λ j M).symm)

variable [Fintype k] [Fact (ringChar k ≠ ℓ)] (n : ℕ) [NeZero n]
  {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

local notation "K₀" => fun χ => (DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)

/-- The Kummer Fourier formula restricted to the punctured target end, with
the target Kummer character written in its uniformizer. -/
def arithmeticKummerFourierEndIso (e : FourierEnd) (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    (ψ : AddChar k (PadicAlgCl ℓ)) (hχ : χ ≠ 1) :
    L((puncturedEndToLine k e)^*⟦Λ⟧).obj
      ((ambientArithmeticFourier k ℓ ψ).obj ((shiftFunctor _ (1 : ℤ)).obj ((J).obj (K₀ χ)))) ≅
      (shiftFunctor _ (1 : ℤ)).obj
        (endKummerGaussComplex k ℓ n hζ₀ e (χ⁻¹ ^ e.coordinateExponent) χ ψ) := by
  let g := puncturedEndToLine k e
  let p := affineLine k ↘ Spec (.of k)
  let H := L((g)^*⟦Λ⟧)
  let G := gaussLine k ℓ n hζ₀ χ ψ
  let Gₐ := L((p)^*⟦Λ⟧).obj G
  let Gη := L((puncturedEndToBase k e)^*⟦Λ⟧).obj G
  let D := (J).obj (K₀ χ⁻¹)
  let V := (lisseComplex ℓ (puncturedEnd k e)
    (endKummerSheaf k ℓ n hζ₀ e (χ⁻¹ ^ e.coordinateExponent))).obj
  let ek : H.obj ((shiftFunctor _ (1 : ℤ)).obj D) ≅ (shiftFunctor _ (1 : ℤ)).obj V :=
    (H.commShiftIso (1 : ℤ)).app D ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso
      (puncturedEndExtensionIso k ℓ e (K₀ χ⁻¹) ≪≫ endCoordinateKummerPullbackIso k ℓ n hζ₀ e χ⁻¹)
  let eg : H.obj Gₐ ≅ Gη :=
    ((leftDerivedUpperStarCompOfEq Λ (puncturedEndToLine_comp_structure k e)).app G).symm
  letI : (tensorRight Gη).CommShift ℤ := DerivedCategory.commShiftTensorRight _ Gη
  exact H.mapIso (arithmeticKummerFourierIso k ℓ n hζ₀ χ ψ hχ) ≪≫
    (Functor.Monoidal.μIso H ((shiftFunctor _ (1 : ℤ)).obj D) Gₐ).symm ≪≫
    (ek ⊗ᵢ eg) ≪≫ ((tensorRight Gη).commShiftIso (1 : ℤ)).app V

end Langlands.Henniart.Laumon
