import Langlands.Correspondence.Laumon.LocalFourierZeroInfinityTransfer
import Langlands.Correspondence.Laumon.LocalFourierKummerInfinityZero
import Langlands.Correspondence.Laumon.LocalFourierTrivialInfinityVanishing
import Langlands.Correspondence.Laumon.LocalFourierRepresentativeProof
import Langlands.Correspondence.Laumon.FourierEndZeroExtension
import Langlands.Correspondence.Laumon.LocalFourierGlobalMonodromyInputs
import Langlands.Correspondence.Laumon.LocalFourierInfinityFactors
import Langlands.Correspondence.Laumon.ArithmeticFourierZeroExtendedUnit

/-!
# The local Fourier transform `F^(0,∞')` of the trivial character

Laumon's Proposition (2.5.3.1)(i) gives `F^(0,∞')(𝟙) ≅ 𝟙`. This module proves this
identification of the degree-one nearby stalk defining `F^(0,∞')` of the trivial line with its
arithmetic action, conditionally on Laumon's Lemme (2.4.2.1)
(`LocalFourierChartComparisonStatement`).

The global input is `j_!𝟙[1]`, the shifted extension by zero of the constant line from `𝔾_m`.
By the `(0,∞')` transfer, the nearby stalk is the generic monodromy at `∞'` of its Fourier
transform; the hypothesis at `(∞, ∞')` of the transfer holds because `F^(∞,∞')(𝟙) = 0`. The
transform of `j_!𝟙[1]` restricts to `𝟙[1]` on the punctured trait at `∞'`, so the generic
monodromy is the generic stalk of `𝟙`.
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

section Geometry

variable (k : Type u) [Field k]

/-- The punctured trait at `∞'` followed by the trait at `∞'` in the dual projective line is the
punctured trait in the affine target followed by its affine chart. -/
theorem puncturedEndToTrait_dualInfinity_comp_infiniteFourierTargetTrait :
    puncturedEndToTrait k .dualInfinity ≫ infiniteFourierTargetTrait k =
      puncturedEndToLine k .dualInfinity ≫ (fourierDualChart k).left := by
  have h := puncturedEndToTrait_comp_endTraitToProjectiveLine_infinity k
  rw [puncturedEndToGm, IsOpenImmersion.lift_fac_assoc] at h
  exact h

end Geometry

section Shift

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- Tensoring with the arithmetic Fourier kernel commutes with the shifts, through the ambient
derived category. -/
noncomputable instance boundedConstructibleFourierKernelTensorCommShift
    (ψ : AddChar k (PadicAlgCl ℓ)) :
    (tensorRight (arithmeticFourierKernel k ℓ ψ)).CommShift ℤ :=
  letI : ((curriedTensor _).flip.obj (arithmeticFourierKernel k ℓ ψ).obj).CommShift ℤ :=
    DerivedCategory.commShiftTensorRight _ (arithmeticFourierKernel k ℓ ψ).obj
  inferInstanceAs (((curriedTensor _).flip.obj (arithmeticFourierKernel k ℓ ψ)).CommShift ℤ)

/-- The bounded constructible arithmetic Fourier transform commutes with the shifts. -/
noncomputable instance boundedConstructibleArithmeticFourierCommShift
    (ψ : AddChar k (PadicAlgCl ℓ)) :
    (boundedConstructibleArithmeticFourier k ℓ ψ).CommShift ℤ := by
  unfold boundedConstructibleArithmeticFourier
  infer_instance

end Shift

section TargetRestriction

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The pullback to the punctured trait at `∞'` of the target complex of the stationary phase
is the pullback of the arithmetic Fourier transform along the punctured trait in the affine
target. -/
def infiniteFourierTargetPuncturedIso (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    L((puncturedEndToTrait k .dualInfinity)^*⟦Λ⟧).obj (infiniteFourierTargetComplex ℓ ψ K) ≅
      L((puncturedEndToLine k .dualInfinity)^*⟦Λ⟧).obj
        ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).obj :=
  ((leftDerivedUpperStarCompOfEq Λ
      (puncturedEndToTrait_dualInfinity_comp_infiniteFourierTargetTrait k)).app
      ((compactifiedArithmeticFourier ℓ ψ).obj K).obj).symm ≪≫
    (leftDerivedUpperStarComp Λ (puncturedEndToLine k .dualInfinity)
      (fourierDualChart k).left).app ((compactifiedArithmeticFourier ℓ ψ).obj K).obj ≪≫
    L((puncturedEndToLine k .dualInfinity)^*⟦Λ⟧).mapIso
      ((boundedConstructibleUpperStarCompatibility Λ ℓ (fourierDualChart k)).symm.app
          ((compactifiedArithmeticFourier ℓ ψ).obj K) ≪≫
        (boundedConstructible _).ι.mapIso ((extendedFourierKernelRestrictionIso k ℓ ψ).app K))

end TargetRestriction

section Unit

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "K₁" => zeroExtendedShift k ℓ (ProEtale.LisseSheaf.unit ℓ)

/-- The pullback of the constant lisse sheaf is the constant lisse sheaf. -/
def lisseUnitUpperStarIso {X Y : Scheme.{u}} (g : X ⟶ Y) :
    (ProEtale.LisseSheaf.unit ℓ (Y := Y)).upperStar ℓ g ≅ ProEtale.LisseSheaf.unit ℓ :=
  (ObjectProperty.fullyFaithfulι _).preimageIso (adicUpperStarUnitIso (l := ℓ) g)

/-- `j_!𝟙[1]` represents the trivial line at `(0,∞')`. -/
def unitOriginRepresentative :
    LocalFourierRepresentative ℓ K₁ (ProEtale.LisseSheaf.unit ℓ) .zeroInfinity :=
  show L((endTraitToChart k .zero)^*⟦Λ⟧).obj (K₁).obj ≅
      (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj
        (localFourierInput ℓ (ProEtale.LisseSheaf.unit ℓ))) ⟦(1 : ℤ)⟧ from
  zeroExtendedShift_originTraitIso ℓ (ProEtale.LisseSheaf.unit ℓ) ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).mapIso
      (localFourierInputIso ℓ (lisseUnitUpperStarIso ℓ (puncturedEndToGm k .zero))))

/-- Under the chart comparison, the degree `-1` global vanishing stalk of `j_!𝟙[1]` at
`(∞, ∞')` vanishes. -/
theorem isZero_globalStalk_infinityInfinity_unit
    (hChart : LocalFourierChartComparisonStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ))
    (hψ : ψ ≠ 1) :
    IsZero (pointStalkCohomology Λ (LocalFourierPhase.globalChart k .infinityInfinity)
      (localFourierGlobalVanishingCycles ℓ ψ .infinityInfinity K₁)
      (localFourierGlobalStrictPoint k .infinityInfinity) (-1)) := by
  obtain ⟨-, h⟩ := nonempty_localFourierGlobalStalkIso_of_chartComparison ℓ ψ .infinityInfinity
    hChart
  obtain ⟨e⟩ := h K₁ (ProEtale.LisseSheaf.unit ℓ)
    (zeroExtendedShiftInfinityRepresentative ℓ (ProEtale.LisseSheaf.unit ℓ)
      (ProEtale.LisseSheaf.unit ℓ) (lisseUnitUpperStarIso ℓ (puncturedEndToGm k .infinity)))
  exact (isZero_localFourierInfinityInfinity_unit ℓ hChart fourierInfinityStationaryPhase ψ
    hψ).of_iso e

/-- **`F^(0,∞')` of the trivial line, given the restriction of the transform at `∞'`.** Under the
chart comparison, an isomorphism from the pullback to the punctured trait at `∞'` of the target
complex of the stationary phase for `j_!𝟙[1]` to `𝟙[1]` makes the degree-one nearby stalk defining
`F^(0,∞')(𝟙)` equivariantly isomorphic to the generic stalk of `𝟙` at `∞'`. -/
theorem localFourierTrivialZeroInfinity_isEquivariantlyIsomorphic_of_targetIso
    (hChart : LocalFourierChartComparisonStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ))
    (hψ : ψ ≠ 1)
    (c : L((puncturedEndToTrait k .dualInfinity)^*⟦Λ⟧).obj (infiniteFourierTargetComplex ℓ ψ K₁) ≅
      ((lisseComplex ℓ (puncturedEnd k .dualInfinity) (ProEtale.LisseSheaf.unit ℓ)).obj)
        ⟦(1 : ℤ)⟧) :
    IsEquivariantlyIsomorphic
      (localFourierNearbyStalkAction ℓ ψ .zeroInfinity
        (localFourierInput (k := k) ℓ (ProEtale.LisseSheaf.unit ℓ)))
      (endGenericStalkAction k ℓ .dualInfinity
        (lisseComplex ℓ (puncturedEnd k .dualInfinity) (ProEtale.LisseSheaf.unit ℓ)).obj) :=
  ((localFourierZeroInfinityNearby_isEquivariantlyIsomorphic_of_representative ℓ ψ hChart hψ K₁
      (ProEtale.LisseSheaf.unit ℓ) (unitOriginRepresentative ℓ)
      (isAdicLisseSheaf_zeroExtendedShift k ℓ (ProEtale.LisseSheaf.unit ℓ))
      (isZero_globalStalk_infinityInfinity_unit ℓ hChart ψ hψ)).trans
    (rationalStalk_isEquivariantlyIsomorphic_congr Λ
      (C := infiniteFourierTargetNearbyCycles ℓ ψ K₁)
      (C' := chartNearbyCycles Λ (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
        (infiniteFourierTargetComplex ℓ ψ K₁)) rfl
      (nearbyCyclesAction Λ (𝟙 (Spec (.of (endRing k)))) (infiniteFourierTargetComplex ℓ ψ K₁))
      (nearbyCyclesAction Λ (𝟙 (Spec (.of (endRing k)))) (infiniteFourierTargetComplex ℓ ψ K₁))
      (fun _ _ => HEq.rfl) (x₀ := Spec.map (CommRingCat.ofHom (endResidue k)))
      (x₀' := endClosedPoint k) rfl (Category.comp_id _) (Category.comp_id _) (-1))).trans
    (nearbyStalk_isEquivariantlyIsomorphic_endGenericStalkAction k ℓ .dualInfinity
      (infiniteFourierTargetComplex ℓ ψ K₁) _ c)

/-- The underlying complex of the extension by zero of the constant lisse line from an open
`U` is the derived extension by zero of the unit. -/
def zeroExtendedLisseUnitObjIso (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (U : X.left.Opens) :
    (zeroExtendedLisse k ℓ X U (ProEtale.LisseSheaf.unit ℓ)).obj ≅
      D(((openOverHom X U).left)_!open⟦Λ⟧).obj (𝟙_ _) :=
  (boundedConstructibleOpenImmersionLowerShriekCompatibility Λ ℓ (openOverHom X U)).app
      (lisseComplex ℓ U (ProEtale.LisseSheaf.unit ℓ)) ≪≫
    D(((openOverHom X U).left)_!open⟦Λ⟧).mapIso (lisseComplexUnitIso ℓ U)

set_option quotPrecheck false in
local notation "J₁" => (boundedConstructibleLowerShriek ℓ (fourierPuncturedInclusion k)).obj (𝟙_ _)

/-- The restriction to the punctured trait at `∞'` of the transform of `j_!𝟙[1]` is `𝟙[1]`. -/
def unitExtensionFourierPuncturedIso (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) :
    L((puncturedEndToLine k .dualInfinity)^*⟦Λ⟧).obj
        ((boundedConstructibleArithmeticFourier k ℓ ψ).obj ((shiftFunctor _ (1 : ℤ)).obj J₁)).obj ≅
      ((lisseComplex ℓ (puncturedEnd k .dualInfinity) (ProEtale.LisseSheaf.unit ℓ)).obj)
        ⟦(1 : ℤ)⟧ :=
  let F := boundedConstructibleArithmeticFourier k ℓ ψ
  let U := boundedConstructibleUpperStar Λ ℓ (fourierPuncturedInclusion k)
  let q' := puncturedEndToGm k .dualInfinity
  have hq : q' ≫ puncturedLineInclusion k = puncturedEndToLine k .dualInfinity :=
    IsOpenImmersion.lift_fac (puncturedLineInclusion k) (puncturedEndToLine k .dualInfinity)
      (range_puncturedEndToLine_subset k .dualInfinity)
  let E : U.obj (F.obj ((shiftFunctor _ (1 : ℤ)).obj J₁)) ≅ (shiftFunctor _ (1 : ℤ)).obj (𝟙_ _) :=
    U.mapIso ((F.commShiftIso (1 : ℤ)).app J₁) ≪≫ (U.commShiftIso (1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso (arithmeticFourier_zeroExtendedUnit_puncturedIso k ℓ ψ hψ)
  (leftDerivedUpperStarCompOfEq Λ hq).app _ ≪≫
    L((q')^*⟦Λ⟧).mapIso
      ((boundedConstructibleUpperStarCompatibility Λ ℓ (fourierPuncturedInclusion k)).symm.app _ ≪≫
        (boundedConstructible _).ι.mapIso E ≪≫
        ((boundedConstructible (condensedRingObj Λ (fourierPuncturedLine k).left)).ι.commShiftIso
          (1 : ℤ)).app (𝟙_ _)) ≪≫
    (L((q')^*⟦Λ⟧).commShiftIso (1 : ℤ)).app
      ((boundedConstructible (condensedRingObj Λ (fourierPuncturedLine k).left)).ι.obj (𝟙_ _)) ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso ((Functor.Monoidal.εIso L((q')^*⟦Λ⟧)).symm ≪≫
      (lisseComplexUnitIso ℓ (puncturedEnd k .dualInfinity)).symm)

/-- The shifted extension by zero of the constant lisse line is the shift of the extension by
zero of the unit. -/
def zeroExtendedShiftUnitIso : K₁ ≅ (shiftFunctor _ (1 : ℤ)).obj J₁ :=
  let c := Compactification.ofIsOpenImmersion (puncturedLineInclusion k)
  let I := (boundedConstructible (condensedRingObj Λ (fourierLine k).left)).ι
  (ObjectProperty.fullyFaithfulι _).preimageIso
    ((I.commShiftIso (1 : ℤ)).app
        (zeroExtendedLisse k ℓ (fourierLine k) (gmOpen k) (ProEtale.LisseSheaf.unit ℓ)) ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso
        (zeroExtendedLisseUnitObjIso ℓ (fourierLine k) (gmOpen k) ≪≫
          (mateOpenTrivialLowerShriek Λ (puncturedLineInclusion k)).symm.app _ ≪≫
          (I.mapIso ((boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ
              (compactificationOverField (fourierPuncturedInclusion k)) c).app (𝟙_ _)) ≪≫
            (boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ
              (f := fourierPuncturedInclusion k) c).app (𝟙_ _)).symm) ≪≫
      ((I.commShiftIso (1 : ℤ)).app J₁).symm)

/-- The restriction to the punctured trait at `∞'` of the target complex of the stationary phase
for `j_!𝟙[1]` is `𝟙[1]`. -/
def unitTargetPuncturedIso (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) :
    L((puncturedEndToTrait k .dualInfinity)^*⟦Λ⟧).obj (infiniteFourierTargetComplex ℓ ψ K₁) ≅
      ((lisseComplex ℓ (puncturedEnd k .dualInfinity) (ProEtale.LisseSheaf.unit ℓ)).obj)
        ⟦(1 : ℤ)⟧ :=
  infiniteFourierTargetPuncturedIso ℓ ψ K₁ ≪≫
    L((puncturedEndToLine k .dualInfinity)^*⟦Λ⟧).mapIso ((boundedConstructible _).ι.mapIso
      ((boundedConstructibleArithmeticFourier k ℓ ψ).mapIso (zeroExtendedShiftUnitIso ℓ))) ≪≫
    unitExtensionFourierPuncturedIso ℓ ψ hψ

/-- **Laumon (2.5.3.1)(i) at `(0,∞')`, from the chart comparison.** For `ψ ≠ 1`, the degree-one
nearby stalk defining `F^(0,∞')(𝟙)`, with its arithmetic action, is equivariantly isomorphic to the
generic stalk of the constant line on the punctured trait at `∞'`, assuming Laumon's
Lemme (2.4.2.1). -/
theorem localFourierTrivialZeroInfinity_isEquivariantlyIsomorphic
    (hChart : LocalFourierChartComparisonStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ))
    (hψ : ψ ≠ 1) :
    IsEquivariantlyIsomorphic
      (localFourierNearbyStalkAction ℓ ψ .zeroInfinity
        (localFourierInput (k := k) ℓ (ProEtale.LisseSheaf.unit ℓ)))
      (endGenericStalkAction k ℓ .dualInfinity
        (lisseComplex ℓ (puncturedEnd k .dualInfinity) (ProEtale.LisseSheaf.unit ℓ)).obj) :=
  localFourierTrivialZeroInfinity_isEquivariantlyIsomorphic_of_targetIso ℓ hChart ψ hψ
    (unitTargetPuncturedIso ℓ ψ hψ)

end Unit

end Langlands.Henniart.Laumon
