import Langlands.Correspondence.Laumon.FourierFiniteCyclesGeometry
import Langlands.Correspondence.Laumon.StrictTargetTraitStructure
import Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeComponents
import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle
import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeCoefficients

/-!
# Invertibility of the comparison at a finite target point

The comparison of the restriction of the transform with the direct image of the chart
kernel, the third components of the proper exchange along the strict finite chart and the
restriction of the vanishing cycles to the point at infinity are isomorphisms.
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

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {κ : Type u} [Field κ] [Algebra k κ]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The strict pullback of the chart kernel is bounded constructible. -/
theorem boundedConstructible_finiteFourierStrictKernel (ψ : AddChar k (PadicAlgCl ℓ)) (a : κ)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    boundedConstructible (condensedRingObj Λ (strictChart (endStrictRingHom κ)
        (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))))
      (strictChartPullback Λ (endStrictRingHom κ)
        (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
        (finiteFourierChartKernel ℓ ψ a K)) := by
  have h0 : boundedConstructible _ (finiteFourierShiftedKernel ℓ ψ K) :=
    (boundedConstructible _).prop_of_iso
      (((boundedConstructible _).ι.commShiftIso (1 : ℤ)).app
        ((fourierKernelZeroExtension k ℓ ψ).obj K))
      ((shiftFunctor _ (1 : ℤ)).obj ((fourierKernelZeroExtension k ℓ ψ).obj K)).property
  exact boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ _
    (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ _ h0)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- The comparison on the identity chart is invertible when the trait restriction is. -/
theorem isIso_finiteFourierTargetComparison (ψ : AddChar k (PadicAlgCl ℓ)) (a : κ)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (h : IsIso (finiteFourierTraitRestrictionMap ℓ ψ κ a K)) :
    IsIso (finiteFourierTargetComparison ℓ ψ a K) := by
  let e := strictChartStructure (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))
  have : IsIso e := isIso_strictChartStructure_id _
  have : L((e)^*⟦Λ⟧).IsEquivalence := isEquivalence_leftDerivedUpperStar_of_isIso Λ e
  have : R((e)_*⟦Λ⟧).IsEquivalence :=
    (derivedUpperStarLowerStarAdjunction Λ e).isEquivalence_right_of_isEquivalence_left
  have : IsIso (derivedUpperStarLowerStarAdjunction Λ e).counit := inferInstance
  dsimp only [finiteFourierTargetComparison]
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_
    (IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ ?last)))))
  case last =>
    refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    exact NatIso.hom_app_isIso _ _
  all_goals infer_instance

end Langlands.Henniart.Laumon
