import Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.CartanZeroReductive
import Langlands.Representation.RealReductive.RhoCoverCharacterDescent
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate

/-! # The integral shift of a ρ-cover differential on the zero Cartan -/

noncomputable section

open Langlands.LinearLieGroup

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private zeroToUnits zeroRangeEquiv zeroExpStructure from
  Langlands.Representation.RealReductive.Schwartz

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}

/-- View an element of the Cartan in `⁰𝔤` in the ambient intersection `𝔥 ∩ ⁰𝔤`. -/
def zeroCartanToCartanZeroLieAlgebra (hI : R.IsInnerType) (h : LieSubalgebra ℝ R.lieAlgebra)
    (X : R.zeroCartanSubalgebra hI h) : R.cartanZeroLieAlgebra h :=
  ⟨R.cartanInclusion h (R.zeroCartanInclusion hI h X), ⟨⟨_, rfl⟩, by
    have hX := R.zeroLieInclusion_mem_lieZeroGroup hI X.val
    rw [← R.range_zeroLieAlgebraInclusion] at hX
    obtain ⟨Y, hY⟩ := hX
    change ((R.zeroLieInclusion hI X.val : R.lieAlgebra) : A) ∈ R.zeroGroupLieAlgebra
    rw [← hY]
    exact Y.property⟩⟩

@[simp]
theorem cartanZeroToCartan_zeroCartanToCartanZeroLieAlgebra (hI : R.IsInnerType)
    (X : R.zeroCartanSubalgebra hI h) :
    R.cartanZeroToCartan h (R.zeroCartanToCartanZeroLieAlgebra hI h X) =
      R.zeroCartanInclusion hI h X :=
  (LinearEquiv.ofInjective (R.cartanInclusion h) (R.cartanInclusion_injective h)).symm_apply_apply _

/-- The two exponentials agree on the Cartan in `⁰𝔤`. -/
theorem cartanZeroExp_zeroCartanToCartanZeroLieAlgebra (hI : R.IsInnerType)
    (X : R.zeroCartanSubalgebra hI h) :
    R.cartanZeroExp h (R.zeroCartanToCartanZeroLieAlgebra hI h X) =
      (R.zeroReductive hI).exp X.val := by
  let Y := R.zeroCartanToCartanZeroLieAlgebra hI h X
  let Z : R.zeroGroupLieAlgebra := ⟨(Y : A), Y.property.2⟩
  have he := (zeroRangeEquiv R).apply_symm_apply ((zeroExpStructure R).expG Z)
  have hv := congrArg (fun z : (zeroToUnits R).range => ((z : Aˣ) : A)) he
  apply Subtype.ext
  apply R.toUnits_injective
  apply Units.ext
  change ((R.toUnits (R.cartanZeroExp h Y : G) : Aˣ) : A) =
    (((R.zeroReductive hI).toUnits ((R.zeroReductive hI).exp X.val) : Aˣ) : A)
  rw [(R.zeroReductive hI).coe_toUnits_exp]
  exact hv

/-- Restrict `λ − ρ` to the zero Cartan, where `λ` is a genuine character's differential
and `ρ` is the half sum of the forms in `P`. The restriction is the differential of a continuous
character on the centralizer of the zero Cartan in the identity component of `⁰G`. -/
theorem isAnalyticallyIntegral_zeroCartan_of_isRhoCoverDifferential
    (hI : R.IsInnerType) (hh : R.IsCartanSubalgebra h)
    {P : Finset (h →ₗ[ℝ] ℂ)} {η : R.rhoCover h P →* ℂˣ} {lam : h →ₗ[ℝ] ℂ}
    (hη : R.IsGenuineRhoCoverCharacter h P η) (hLam : R.IsRhoCoverDifferential h P η lam) :
    (R.zeroReductive hI).IsAnalyticallyIntegral (R.zeroCartanSubalgebra hI h)
      ((lam - R.rhoFunctional h P) ∘ₗ (R.zeroCartanInclusion hI h).toLinearMap) := by
  let B := (R.zeroReductive hI).compactCartanSubgroup (R.zeroCartanSubalgebra hI h)
  have hB : B ≤ R.cartanSubgroup h := by
    dsimp only [B]
    rw [R.compactCartanSubgroup_zeroCartanSubalgebra hI hh]
    exact inf_le_left
  let ι := Subgroup.inclusion hB
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hCont : Continuous (R.rhoSquareCharacter h P) := by
    have he : Continuous fun b : R.cartanSubgroup h => ∏ α ∈ P, R.cartanRootCharacter h α b :=
      continuous_finsetProd _ fun α _ => R.continuous_cartanRootCharacter h α
    exact he.congr fun b => (rhoSquareCharacter_apply (R := R) (𝔥 := h) P b).symm
  refine ⟨(rhoCoverCharacterToBase hη).comp ι,
    (continuous_rhoCoverCharacterToBase hη hCont.continuousAt).comp hι, ?_⟩
  intro X b hb
  have he :
      ((ι b : R.cartanSubgroup h) : R.zeroGroup) =
        R.cartanZeroExp h (R.zeroCartanToCartanZeroLieAlgebra hI h X) := by
    rw [R.cartanZeroExp_zeroCartanToCartanZeroLieAlgebra]
    exact hb
  simpa only [MonoidHom.comp_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap,
    cartanZeroToCartan_zeroCartanToCartanZeroLieAlgebra] using
    rhoCoverCharacterToBase_exp hη hLam _ (ι b) he

/-- All the differentials of a given ρ-cover character have the same regularity. -/
theorem isRegularParameter_iff_of_isRhoCoverDifferential (hh : R.IsCartanSubalgebra h)
    {P : Finset (h →ₗ[ℝ] ℂ)} {η : R.rhoCover h P →* ℂˣ} {lam lam' : h →ₗ[ℝ] ℂ}
    (hLam : R.IsRhoCoverDifferential h P η lam) (hLam' : R.IsRhoCoverDifferential h P η lam') :
    R.IsRegularParameter h lam ↔ R.IsRegularParameter h lam' :=
  R.isRegularParameter_iff_of_eq_on_cartanZeroLieAlgebra hh
    (isRhoCoverDifferential_eq_on_cartanZeroLieAlgebra hLam hLam')

end Langlands.RealReductive.RealReductiveGroup
