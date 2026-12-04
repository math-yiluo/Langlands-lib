import Langlands.Correspondence.Laumon.ArithmeticKummerInversion
import Langlands.Correspondence.Laumon.LocalTameFourier

/-!
# Restricting the arithmetic Kummer line to a punctured end trait

The global line coordinate restricts to the uniformizer at a zero end and
to its inverse at an infinity end. Pullback of a Kummer complex accordingly
gives the character or the inverse character in the uniformizer.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

set_option quotPrecheck false

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

/-- In the uniformizer `t`, the global coordinate at an end is `t ^ ε`, where
`ε = 1` at zero and `ε = -1` at infinity. -/
theorem puncturedEndToGm_eq_uniformizer_pow (e : FourierEnd) :
    puncturedEndToGm k e = endUniformizerToGm k e ≫ gmZPow k e.coordinateExponent := by
  apply gm_hom_ext
  · rw [Category.assoc, gmZPow_comp_gmStructure, puncturedEndToGm_comp_gmStructure,
      endUniformizerToGm, gmSpecHom_comp_gmStructure]
    rfl
  · let a : (endField k)ˣ := Units.mk0 _ (endUniformizer_coe_ne_zero k e)
    let b := (Scheme.ΓSpecIso (.of (endField k))).inv.hom
    let g := endUniformizerToGm k e
    have hu : Units.map g.appTop.hom.toMonoidHom (gmUnit k) = Units.map b.toMonoidHom a := by
      apply Units.ext
      exact gmSpecHom_appTop_gmCoordinate _ _
    have hp : Units.map b.toMonoidHom (a ^ e.coordinateExponent) =
        Units.map g.appTop.hom.toMonoidHom (gmUnit k ^ e.coordinateExponent) := by
      rw [map_zpow, map_zpow, hu]
    rw [puncturedEndToGm_appTop_gmCoordinate, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      gmZPow_appTop_gmCoordinate]
    have ha : (↑(a ^ e.coordinateExponent) : endField k) = endLineCoordinate k e := by
      rw [Units.val_zpow_eq_zpow_val]
      rfl
    exact (congrArg b ha.symm).trans (congrArg Units.val hp)

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) [NeZero n]
  {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "K₀" => fun χ => (DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)

/-- Pulling back in the uniformizer coordinate gives the degree-zero complex
of the local lisse Kummer sheaf. -/
def endUniformizerKummerPullbackIso (e : FourierEnd) (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    L((endUniformizerToGm k e)^*⟦Λ⟧).obj (K₀ χ) ≅
      (lisseComplex ℓ (puncturedEnd k e) (endKummerSheaf k ℓ n hζ₀ e χ)).obj := by
  let g := endUniformizerToGm k e
  let E := adicSheafEquivCondensedMod ℓ (gmOpen k)
  let M := kummerLine k ℓ n hζ₀ χ
  exact (leftDerivedUpperStarIsoMapDerivedCategory Λ g).app _ ≪≫
    ((g)^*⟦Λ⟧.mapDerivedCategorySingleFunctor 0).app M ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((g)^*⟦Λ⟧.mapIso (E.counitIso.app M).symm ≪≫
        ((adicUpperStarCompCondensedModIso ℓ g).app (E.inverse.obj M)).symm)

/-- Restriction of an arithmetic Kummer line in the global coordinate at an
end gives its character raised to the exponent of the global coordinate in
the uniformizer. -/
def endCoordinateKummerPullbackIso (e : FourierEnd) (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    L((puncturedEndToGm k e)^*⟦Λ⟧).obj (K₀ χ) ≅
      (lisseComplex ℓ (puncturedEnd k e)
        (endKummerSheaf k ℓ n hζ₀ e (χ ^ e.coordinateExponent))).obj := by
  refine (leftDerivedUpperStarCompOfEq Λ (puncturedEndToGm_eq_uniformizer_pow k e).symm).app _ ≪≫ ?_
  let F := L((endUniformizerToGm k e)^*⟦Λ⟧)
  let pull (g : (gmOpen k : Scheme.{u}) ⟶ gmOpen k) := L((g)^*⟦Λ⟧).obj (K₀ χ)
  let V (c : AddChar (ZMod n) (PadicAlgCl ℓ)) :=
    (lisseComplex ℓ (puncturedEnd k e) (endKummerSheaf k ℓ n hζ₀ e c)).obj
  change F.obj (pull (gmZPow k e.coordinateExponent)) ≅ V (χ ^ e.coordinateExponent)
  have he : e.coordinateExponent = 1 ∨ e.coordinateExponent = -1 := by
    cases e <;> decide
  by_cases hzero : e.coordinateExponent = 1
  · have hg := (congrArg (gmZPow k) hzero).trans (gmZPow_one k)
    have hc := (congrArg (χ ^ ·) hzero).trans (zpow_one χ)
    exact F.mapIso (eqToIso (congrArg pull hg) ≪≫ (leftDerivedUpperStarId Λ _).app (K₀ χ)) ≪≫
      endUniformizerKummerPullbackIso k ℓ n hζ₀ e χ ≪≫ eqToIso (congrArg V hc.symm)
  · have hinfty := he.resolve_left hzero
    have hg := congrArg (gmZPow k) hinfty
    have hc := (congrArg (χ ^ ·) hinfty).trans (zpow_neg_one χ)
    exact F.mapIso (eqToIso (congrArg pull hg) ≪≫ kummerLineInversionIso k ℓ n hζ₀ χ) ≪≫
      endUniformizerKummerPullbackIso k ℓ n hζ₀ e χ⁻¹ ≪≫ eqToIso (congrArg V hc.symm)

end Langlands.Henniart.Laumon
