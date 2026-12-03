import Langlands.Correspondence.Laumon.FourierTraitRestrictionIsomorphisms
import Langlands.Correspondence.Laumon.FourierStrictExchangeCoherence
import Langlands.Correspondence.Laumon.FourierGenericRestrictionEquivariance

/-!
# Cartesian restriction of the arithmetic Fourier transform

The finite and infinite target charts are pointed strict localizations. Their Cartesian
restrictions are given by weakly étale base change and satisfy the specialization,
Galois and coefficient comparisons of `ArithmeticFourierTraitRestrictionStatement`.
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

set_option maxHeartbeats 60000 in
/-- The arithmetic Fourier transform has the two canonical Cartesian restrictions of Laumon
(2.3.2.1)(iii) and (2.3.3.1)(iii), with their specialization, descent and scalar comparisons. -/
theorem arithmeticFourierTraitRestriction : ArithmeticFourierTraitRestrictionStatement.{u} := by
  intro k _ _ ℓ _ _ ψ
  constructor
  · intro κ _ _ _ a
    let p := finiteFourierProjection k
    let b := finiteFourierTargetTrait k κ a
    have hb := isPointedFourierStrictTarget_finiteFourierTargetTrait (k := k) a
    refine ⟨hb, isFourierStrictExchange_of_isPointedFourierStrictTarget p b hb,
      isFourierStrictExchangeCoherent p b, ?_⟩
    intro K
    exact ⟨isIso_finiteFourierTraitRestrictionMap ℓ ψ κ a K,
      isFourierTargetSpecializationCompatible (Profinite.padicAlgClRingObj ℓ)
        (finiteFourierTraitRestrictionMap ℓ ψ κ a K)⟩
  · let p := infiniteFourierProjection k
    let b := infiniteFourierTargetTrait k
    have hb := isPointedFourierStrictTarget_infiniteFourierTargetTrait (k := k)
    refine ⟨hb, isFourierStrictExchange_of_isPointedFourierStrictTarget p b hb,
      isFourierStrictExchangeCoherent p b, ?_⟩
    intro K
    exact ⟨isIso_infiniteFourierTraitRestrictionMap ℓ ψ K,
      isIso_infiniteFourierGenericRestrictionMap ℓ ψ K,
      isFourierTargetSpecializationCompatible (Profinite.padicAlgClRingObj ℓ)
        (infiniteFourierTraitRestrictionMap ℓ ψ K),
      isInfiniteFourierGenericRestrictionEquivariant ℓ ψ K⟩

end Langlands.Henniart.Laumon
