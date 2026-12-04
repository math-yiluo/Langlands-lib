import Langlands.Correspondence.Laumon.NearbyBaseLineTwistSquares
import Langlands.Correspondence.Laumon.NearbyBaseLineTwistCoefficient

/-!
# Nearby cycles on charts over the end trait commute with twisting by a base complex

The theorem `nearbyBaseLineTensor` proves `NearbyBaseLineTensorStatement`. The conventions for
nearby cycles and specialization are those of SGA 7 XIII (1.4.2.2), (2.1.1)–(2.1.2); the twist
`nearbyBaseLineTwist` is the dualizable projection formula
`NearbyCyclesModel.nearbyCyclesTwistIso`. On every chart `f : X ⟶ Spec (endRing k)` over the
end trait and for every dualizable `W₀` on `Spec k`:

* the pullback `W` of `W₀` to the strict chart is dualizable (`isDualizable_strictBaseLine`), and
  so is the pullback of `T_a W₀` for a coefficient change `a`
  (`isDualizable_baseLineCoefficientChange`);
* the twist `nearbyBaseLineTwist` is compatible with specialization and with the arithmetic
  action (`isNearbyBaseLineTwist`);
* the twists for `(B, W₀)` and `(T_a B, T_a W₀)` correspond under the coefficient comparisons
  (`isNearbyBaseLineTwistCoefficient`).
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

/-- Nearby cycles on charts over the end trait commute with twisting by a dualizable complex
pulled back from `Spec k`, compatibly with specialization, the arithmetic action and the
coefficient changes (with the nearby-cycles and specialization conventions of SGA 7 XIII
(1.4.2.2), (2.1.1)–(2.1.2)). -/
theorem nearbyBaseLineTensor : NearbyBaseLineTensorStatement.{u} := by
  intro k _ _ X f
  refine ⟨fun Λ _ _ W₀ hW₀ => ⟨isDualizable_strictBaseLine f Λ hW₀,
    fun B => isNearbyBaseLineTwist f Λ W₀ _ B⟩, ?_⟩
  intro Λ Λ' _ _ _ _ a _ W₀ hW₀
  exact ⟨isDualizable_strictBaseLine f Λ hW₀,
    isDualizable_strictBaseLine f Λ' (isDualizable_baseLineCoefficientChange a hW₀),
    fun B => isNearbyBaseLineTwistCoefficient f a W₀ _ _ B⟩

end Langlands.Henniart.Laumon
