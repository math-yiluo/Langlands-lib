import Langlands.Correspondence.Laumon.LocalFourierTrivialZeroInfinity
import Langlands.Correspondence.Laumon.LocalFourierTameInfinityVanishing
import Langlands.Correspondence.Laumon.TameFourierInfinityNearbyVanishingProof
import Langlands.Correspondence.Laumon.KummerFourierEndRestriction
import Langlands.Correspondence.Laumon.EndKummerRestriction

/-!
# The local Fourier transform `F^(0,∞')` of a Kummer character

For a nontrivial Kummer character `χ`, Laumon's Proposition (2.5.3.1)(ii) computes
`F^(0,∞')(K_χ(t)) ≅ K_χ(t') ⊗ G(χ, ψ)`. This module proves this identification of the degree-one
nearby stalk defining `F^(0,∞')` with its arithmetic action, conditionally on Laumon's
Lemme (2.4.2.1) (`LocalFourierChartComparisonStatement`).

The global input is `j_!K_χ[1]`, the shifted extension by zero of the Kummer lisse line from
`𝔾_m`. Its restriction to the punctured trait at `0` is `K_χ(t)`, and to the punctured trait at
`∞` it is `K_{χ⁻¹}(t)`, on which `F^(∞,∞')` vanishes. By the `(0,∞')` transfer, the nearby stalk
is the generic monodromy at `∞'` of the Fourier transform, which restricts to
`(K_χ(t') ⊗ G(χ, ψ))[1]` on the punctured trait at `∞'`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Kummer

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
set_option quotPrecheck false in
local notation "Kχ" => fun χ => zeroExtendedShift k ℓ (kummerLisseSheaf k ℓ n hζ₀ χ)

/-- The complex of the Kummer lisse line is the Kummer line in degree zero. -/
def kummerLisseComplexIso (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    (lisseComplex ℓ (gmOpen k) (kummerLisseSheaf k ℓ n hζ₀ χ)).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ) :=
  (DerivedCategory.singleFunctor _ 0).mapIso
    ((ProEtale.adicSheafEquivCondensedMod ℓ (gmOpen k)).counitIso.app (kummerLine k ℓ n hζ₀ χ))

/-- Pulling the complex of a lisse sheaf on `𝔾_m` back to a punctured end gives the complex of
the pulled-back lisse sheaf. -/
def lisseComplexPuncturedEndIso (e : FourierEnd) (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    L((puncturedEndToGm k e)^*⟦Λ⟧).obj (lisseComplex ℓ (gmOpen k) F).obj ≅
      localFourierInput ℓ (F.upperStar ℓ (puncturedEndToGm k e)) :=
  leftDerivedUpperStarSingleIso Λ (puncturedEndToGm k e) _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((adicUpperStarCompCondensedModIso ℓ (puncturedEndToGm k e)).symm.app F.obj)

/-- The input complex of the restriction of the Kummer lisse line to a punctured end is the
complex of the Kummer sheaf of `χ` raised to the exponent of the coordinate in the uniformizer. -/
def kummerEndInputIso (e : FourierEnd) (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    localFourierInput ℓ ((kummerLisseSheaf k ℓ n hζ₀ χ).upperStar ℓ (puncturedEndToGm k e)) ≅
      (lisseComplex ℓ (puncturedEnd k e)
        (endKummerSheaf k ℓ n hζ₀ e (χ ^ e.coordinateExponent))).obj :=
  (lisseComplexPuncturedEndIso ℓ e _).symm ≪≫
    L((puncturedEndToGm k e)^*⟦Λ⟧).mapIso (kummerLisseComplexIso ℓ n hζ₀ χ) ≪≫
    endCoordinateKummerPullbackIso k ℓ n hζ₀ e χ

/-- `j_!K_χ[1]` represents `K_χ(t)` at `(0,∞')`. -/
def kummerOriginRepresentative (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    LocalFourierRepresentative ℓ (Kχ χ) (endKummerSheaf k ℓ n hζ₀ .zero χ) .zeroInfinity :=
  have hc : χ ^ FourierEnd.zero.coordinateExponent = χ := by
    rw [show FourierEnd.zero.coordinateExponent = 1 from rfl, zpow_one]
  show L((endTraitToChart k .zero)^*⟦Λ⟧).obj (Kχ χ).obj ≅
      (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj
        (localFourierInput ℓ (endKummerSheaf k ℓ n hζ₀ .zero χ))) ⟦(1 : ℤ)⟧ from
  zeroExtendedShift_originTraitIso ℓ (kummerLisseSheaf k ℓ n hζ₀ χ) ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).mapIso
      (kummerEndInputIso ℓ n hζ₀ .zero χ ≪≫
        eqToIso (congrArg (fun c => (lisseComplex ℓ (puncturedEnd k .zero)
          (endKummerSheaf k ℓ n hζ₀ .zero c)).obj) hc)))

/-- `j_!K_χ[1]` represents `K_{χ⁻¹}(t)` at `(∞,∞')`. -/
def kummerInfinityInfinityRepresentative (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    LocalFourierRepresentative ℓ (Kχ χ) (endKummerSheaf k ℓ n hζ₀ .infinity χ⁻¹)
      .infinityInfinity :=
  have hc : χ ^ FourierEnd.infinity.coordinateExponent = χ⁻¹ := by
    rw [show FourierEnd.infinity.coordinateExponent = -1 from rfl, zpow_neg_one]
  show L((puncturedEndToLine k .infinity)^*⟦Λ⟧).obj (Kχ χ).obj ≅
      (localFourierInput ℓ (endKummerSheaf k ℓ n hζ₀ .infinity χ⁻¹)) ⟦(1 : ℤ)⟧ from
  zeroExtendedShift_puncturedInfinityIso ℓ (kummerLisseSheaf k ℓ n hζ₀ χ) ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (kummerEndInputIso ℓ n hζ₀ .infinity χ ≪≫
      eqToIso (congrArg (fun c => (lisseComplex ℓ (puncturedEnd k .infinity)
        (endKummerSheaf k ℓ n hζ₀ .infinity c)).obj) hc))

/-- Under the chart comparison, for `χ ≠ 1` and `ψ ≠ 1`, the degree `-1` global vanishing stalk of
`j_!K_χ[1]` at `(∞, ∞')` vanishes. -/
theorem isZero_globalStalk_infinityInfinity_kummer
    (hChart : LocalFourierChartComparisonStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ))
    (hψ : ψ ≠ 1) (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (hχ : χ ≠ 1) :
    IsZero (pointStalkCohomology Λ (LocalFourierPhase.globalChart k .infinityInfinity)
      (localFourierGlobalVanishingCycles ℓ ψ .infinityInfinity (Kχ χ))
      (localFourierGlobalStrictPoint k .infinityInfinity) (-1)) := by
  obtain ⟨-, h⟩ := nonempty_localFourierGlobalStalkIso_of_chartComparison ℓ ψ .infinityInfinity
    hChart
  obtain ⟨e⟩ := h (Kχ χ) (endKummerSheaf k ℓ n hζ₀ .infinity χ⁻¹)
    (kummerInfinityInfinityRepresentative ℓ n hζ₀ χ)
  exact (isZero_localFourierInfinityInfinity_kummer k ℓ n hζ₀ χ⁻¹ ψ
    tameFourierInfinityNearbyVanishing (inv_ne_one.mpr hχ) hψ).of_iso e

/-- The underlying complex of the extension by zero of a lisse sheaf from an open `U` is the
derived extension by zero of any complex isomorphic to its complex. -/
def zeroExtendedLisseObjIsoOfIso (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (U : X.left.Opens) (F : ProEtale.LisseSheaf ℓ U)
    {M : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj Λ U))} (e : (lisseComplex ℓ U F).obj ≅ M) :
    (zeroExtendedLisse k ℓ X U F).obj ≅ D(((openOverHom X U).left)_!open⟦Λ⟧).obj M :=
  (boundedConstructibleOpenImmersionLowerShriekCompatibility Λ ℓ (openOverHom X U)).app
    (lisseComplex ℓ U F) ≪≫ D(((openOverHom X U).left)_!open⟦Λ⟧).mapIso e

/-- The shifted extension by zero of the Kummer lisse line is `kummerExtensionShift`. -/
def zeroExtendedShiftKummerIso (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Kχ χ ≅ kummerExtensionShift k ℓ n hζ₀ χ :=
  let c := Compactification.ofIsOpenImmersion (puncturedLineInclusion k)
  let I := (boundedConstructible (condensedRingObj Λ (fourierLine k).left)).ι
  (ObjectProperty.fullyFaithfulι _).preimageIso
    ((I.commShiftIso (1 : ℤ)).app
        (zeroExtendedLisse k ℓ (fourierLine k) (gmOpen k) (kummerLisseSheaf k ℓ n hζ₀ χ)) ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso
        (zeroExtendedLisseObjIsoOfIso ℓ (fourierLine k) (gmOpen k) (kummerLisseSheaf k ℓ n hζ₀ χ)
            (kummerLisseComplexIso ℓ n hζ₀ χ) ≪≫
          (mateOpenTrivialLowerShriek Λ (puncturedLineInclusion k)).symm.app _ ≪≫
          (I.mapIso ((boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ
              (compactificationOverField (fourierPuncturedInclusion k)) c).app
                (boundedConstructibleKummerLine k ℓ n hζ₀ χ)) ≪≫
            (boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ
              (f := fourierPuncturedInclusion k) c).app
                (boundedConstructibleKummerLine k ℓ n hζ₀ χ)).symm) ≪≫
      ((I.commShiftIso (1 : ℤ)).app ((boundedConstructibleLowerShriek ℓ
        (fourierPuncturedInclusion k)).obj (boundedConstructibleKummerLine k ℓ n hζ₀ χ))).symm)

/-- The restriction to the punctured trait at `∞'` of the target complex of the stationary phase
for `j_!K_χ[1]` is `(K_χ(t') ⊗ G(χ, ψ))[1]`, for `χ ≠ 1`. -/
def kummerTargetPuncturedIso (ψ : AddChar k (PadicAlgCl ℓ)) (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    (hχ : χ ≠ 1) :
    L((puncturedEndToTrait k .dualInfinity)^*⟦Λ⟧).obj (infiniteFourierTargetComplex ℓ ψ (Kχ χ)) ≅
      (endKummerGaussComplex k ℓ n hζ₀ .dualInfinity χ χ ψ) ⟦(1 : ℤ)⟧ :=
  have hc : χ⁻¹ ^ FourierEnd.dualInfinity.coordinateExponent = χ := by
    rw [show FourierEnd.dualInfinity.coordinateExponent = -1 from rfl, zpow_neg_one, inv_inv]
  infiniteFourierTargetPuncturedIso ℓ ψ (Kχ χ) ≪≫
    L((puncturedEndToLine k .dualInfinity)^*⟦Λ⟧).mapIso
      ((boundedConstructible _).ι.mapIso ((boundedConstructibleArithmeticFourier k ℓ ψ).mapIso
          (zeroExtendedShiftKummerIso ℓ n hζ₀ χ)) ≪≫
        (boundedConstructibleArithmeticFourierCompatibility k ℓ ψ).app
          (kummerExtensionShift k ℓ n hζ₀ χ) ≪≫
        (ambientArithmeticFourier k ℓ ψ).mapIso (kummerExtensionShiftObjIso k ℓ n hζ₀ χ)) ≪≫
    arithmeticKummerFourierEndIso k ℓ n hζ₀ .dualInfinity χ ψ hχ ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (eqToIso (congrArg
      (fun c => endKummerGaussComplex k ℓ n hζ₀ .dualInfinity c χ ψ) hc))

/-- **Laumon (2.5.3.1)(ii) at `(0,∞')`, from the chart comparison.** For `ψ ≠ 1` and a nontrivial
Kummer character `χ`, the degree-one nearby stalk defining `F^(0,∞')(K_χ(t))`, with its arithmetic
action, is equivariantly isomorphic to the generic stalk of `K_χ(t') ⊗ G(χ, ψ)` on the punctured
trait at `∞'`, assuming Laumon's Lemme (2.4.2.1). -/
theorem localFourierKummerZeroInfinity_isEquivariantlyIsomorphic
    (hChart : LocalFourierChartComparisonStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ))
    (hψ : ψ ≠ 1) (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (hχ : χ ≠ 1) :
    IsEquivariantlyIsomorphic
      (localFourierNearbyStalkAction ℓ ψ .zeroInfinity
        (localFourierInput ℓ (endKummerSheaf k ℓ n hζ₀ .zero χ)))
      (endGenericStalkAction k ℓ .dualInfinity
        (endKummerGaussComplex k ℓ n hζ₀ .dualInfinity χ χ ψ)) :=
  ((localFourierZeroInfinityNearby_isEquivariantlyIsomorphic_of_representative ℓ ψ hChart hψ
      (Kχ χ) (endKummerSheaf k ℓ n hζ₀ .zero χ) (kummerOriginRepresentative ℓ n hζ₀ χ)
      (isAdicLisseSheaf_zeroExtendedShift k ℓ (kummerLisseSheaf k ℓ n hζ₀ χ))
      (isZero_globalStalk_infinityInfinity_kummer ℓ n hζ₀ hChart ψ hψ χ hχ)).trans
    (rationalStalk_isEquivariantlyIsomorphic_congr Λ
      (C := infiniteFourierTargetNearbyCycles ℓ ψ (Kχ χ))
      (C' := chartNearbyCycles Λ (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
        (infiniteFourierTargetComplex ℓ ψ (Kχ χ))) rfl
      (nearbyCyclesAction Λ (𝟙 (Spec (.of (endRing k))))
        (infiniteFourierTargetComplex ℓ ψ (Kχ χ)))
      (nearbyCyclesAction Λ (𝟙 (Spec (.of (endRing k))))
        (infiniteFourierTargetComplex ℓ ψ (Kχ χ)))
      (fun _ _ => HEq.rfl) (x₀ := Spec.map (CommRingCat.ofHom (endResidue k)))
      (x₀' := endClosedPoint k) rfl (Category.comp_id _) (Category.comp_id _) (-1))).trans
    (nearbyStalk_isEquivariantlyIsomorphic_endGenericStalkAction k ℓ .dualInfinity
      (infiniteFourierTargetComplex ℓ ψ (Kχ χ)) _ (kummerTargetPuncturedIso ℓ n hζ₀ ψ χ hχ))

end Kummer

end Langlands.Henniart.Laumon
