import Langlands.Correspondence.Laumon.ArithmeticKummerFourierPunctured
import Langlands.Correspondence.Laumon.GmUnitMaps
import Langlands.Correspondence.Laumon.TraitNearbyGenericVanishing

/-!
# Nearby cycles at the finite target of the constant Fourier input

Let `k` be a finite field, `ℓ` a prime different from its characteristic, and
`ψ` a nontrivial additive character of `k` with values in `Q̄ℓ`. The arithmetic
Fourier transform for `ψ` of the constant input is supported at the origin
(for the trivial character it is not). Its pullback to the finite target trait
at zero has zero generic restriction and hence zero nearby cycles.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj ZeroObject

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

local notation "η₀" => puncturedEndToTrait k FourierEnd.dualZero

private theorem puncturedEndToTrait_dualZero_comp_finiteTargetTrait :
    η₀ ≫ finiteFourierTargetTrait k k 0 = puncturedEndToLine k .dualZero := by
  have h : CommRingCat.ofHom (Polynomial.eval₂RingHom
        ((endRing k).subtype.comp (endConstantHom k)) (endLineCoordinate k .dualZero)) =
      CommRingCat.ofHom (Polynomial.eval₂RingHom ((endConstantHom k).comp (algebraMap k k))
          (endConstantHom k 0 + endUniformizer k .dualZero)) ≫
        CommRingCat.ofHom (endRing k).subtype := by
    ext c <;> simp [endLineCoordinate, FourierEnd.coordinateExponent]
  simp only [puncturedEndToTrait, finiteFourierTargetTrait, puncturedEndToLine]
  rw [h, Spec.map_comp]
  exact (Category.assoc _ _ _).symm

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "j" => fourierPuncturedInclusion k

/-- The finite target nearby cycles of the Fourier transform of the constant
input with perverse shift `[1]` vanish at the origin trait. -/
theorem isZero_finiteFourierTargetNearby_constantShift (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) :
    IsZero (chartNearbyCycles Λ (endStrictRingHom k) (𝟙 (Spec (CommRingCat.of (endRing k))))
      (finiteFourierTargetComplex ℓ ψ (0 : k) ((shiftFunctor _ (1 : ℤ)).obj (𝟙_ _)))) := by
  let F := boundedConstructibleArithmeticFourier k ℓ ψ
  let U := boundedConstructibleUpperStar Λ ℓ j
  let Q := F ⋙ U
  let b := finiteFourierTargetTrait k k 0
  let g := puncturedEndToGm k .dualZero
  let S := shiftFunctor (Dᵇc((fourierLine k).left)⟦Λ⟧) (1 : ℤ)
  let M := F.obj (S.obj (𝟙_ _))
  have h : IsZero (Q.obj (S.obj (𝟙_ _))) :=
    ((shiftFunctor _ (1 : ℤ)).map_isZero
      (isZero_arithmeticFourier_constant_punctured k ℓ ψ hψ)).of_iso
      (U.mapIso (arithmeticFourierShiftOneIso k ℓ ψ (𝟙_ _)) ≪≫
        (U.commShiftIso (1 : ℤ)).app (F.obj (𝟙_ _)))
  have hM : IsZero (L(((j).left)^*⟦Λ⟧).obj M.obj) :=
    ((boundedConstructible _).ι.map_isZero h).of_iso
      ((boundedConstructibleUpperStarCompatibility Λ ℓ j).app M).symm
  have hg₁ : g ≫ (j).left = puncturedEndToLine k .dualZero :=
    IsOpenImmersion.lift_fac (j).left (puncturedEndToLine k .dualZero)
      (range_puncturedEndToLine_subset k .dualZero)
  have hg : g ≫ (j).left = η₀ ≫ b :=
    hg₁.trans (puncturedEndToTrait_dualZero_comp_finiteTargetTrait k).symm
  apply isZero_identityChartNearbyCycles_of_isZero_punctured k Λ .dualZero
  exact (L((g)^*⟦Λ⟧).map_isZero hM).of_iso
    (((leftDerivedUpperStarComp Λ η₀ b).app M.obj).symm ≪≫
      (leftDerivedUpperStarCompOfEq Λ hg).app M.obj)

/-- The identification of the finite-target nearby cycles of the transform of the shifted
constant input at the origin trait with the zero complex. -/
def finiteFourierTargetNearbyConstantShiftIsoZero (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) :
    chartNearbyCycles Λ (endStrictRingHom k) (𝟙 (Spec (CommRingCat.of (endRing k))))
      (finiteFourierTargetComplex ℓ ψ (0 : k) ((shiftFunctor _ (1 : ℤ)).obj (𝟙_ _))) ≅ 0 :=
  (isZero_finiteFourierTargetNearby_constantShift k ℓ ψ hψ).isoZero

end Langlands.Henniart.Laumon
