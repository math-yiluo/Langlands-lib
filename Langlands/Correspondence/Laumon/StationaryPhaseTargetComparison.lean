import Langlands.Correspondence.Laumon.StationaryPhase
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionLowerStarFullyFaithful

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- At infinity, invertibility of the arithmetic Fourier trait restriction implies
invertibility of the associated comparison on the strict identity chart. -/
def InfiniteFourierTargetComparisonReductionStatement : Prop :=
  ArithmeticFourierTraitRestrictionStatement.{u} →
    ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
      (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
      IsIso (infiniteFourierTargetComparison ℓ ψ K)

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
/-- All factors of the target comparison are invertible when the trait restriction is. -/
theorem isIso_infiniteFourierTargetComparison (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (hT : IsIso (infiniteFourierTraitRestrictionMap ℓ ψ K)) :
    IsIso (infiniteFourierTargetComparison ℓ ψ K) := by
  dsimp only [infiniteFourierTargetComparison]
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_
    (IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ ?_)))))
  · exact NatIso.isIso_app_of_isIso _ _
  · exact NatIso.isIso_app_of_isIso _ _
  · refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    exact hT
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _ inferInstance
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _ (NatIso.isIso_app_of_isIso _ _)
  · refine @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ ?_ _
    exact isIso_derivedUpperStarLowerStarAdjunction_counit_of_isOpenImmersion _ _
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _ (NatIso.isIso_app_of_isIso _ _)

/-- The arithmetic trait restriction supplies the invertible factor in the target comparison. -/
theorem infiniteFourierTargetComparisonReduction : InfiniteFourierTargetComparisonReductionStatement := by
  intro hTrait k _ _ ℓ _ _ ψ K
  exact isIso_infiniteFourierTargetComparison ℓ ψ K (((hTrait k ℓ ψ).2.2.2.2 K).1)

end Langlands.Henniart.Laumon
