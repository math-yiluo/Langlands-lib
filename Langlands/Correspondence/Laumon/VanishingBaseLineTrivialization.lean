import Langlands.Correspondence.Laumon.VanishingBaseLineTwist
import Langlands.Correspondence.Laumon.ChartConeTensorUnit
import Langlands.CategoryTheory.DerivedConeTensorTrivialization
import Langlands.Correspondence.Laumon.ChartConeActionLaws
import Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction

/-!
# Twists of the vanishing cycles of a strict chart followed by trivializations

Let `f : X ⟶ Spec (endRing k)` be a chart over the end trait of a field `k`, `B` a complex on `X`
and `W₀` a complex on `Spec k`, with pullback `W` to the strict chart. For every trivialization
`t : W ≅ 𝟙`, the map of vanishing cycles of the strict-chart cone system at the isomorphism
`(B ⊗ W₀|_X)^nr ≅ B^nr` (`strictBaseLineTensorIso : (B ⊗ W₀|_X)^nr ≅ B^nr ⊗ W`, followed by
`B^nr ◁ t` and the right unitor) is the twist `vanishingBaseLineTwist` followed by `Φ(B) ◁ Li^* t`,
the inverse unit comparison of `Li^*` and the right unitor
(`isVanishingBaseLineTrivialization_chart`, the
predicate `IsVanishingBaseLineTrivialization` of
`Langlands.Correspondence.Laumon.LocalFourierBaseChange`).

The proof is `DerivedTensorCone.transportMap_comp_rightUnitor` for the cone triangles of
specialization with the unit law `chartConeTensorHom_unit_hom₃`, applied with the tactic
`hkapply` (module `Langlands.Tactic.KernelCongr`), whose conversions between the instances of the
generic results and those of the statement are checked by the kernel.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open Langlands.DerivedCone Langlands.DerivedTensorCone

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
  (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
    Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))

/-- **Twists of vanishing cycles followed by trivializations.** For every trivialization
`t : W ≅ 𝟙` of the pullback `W` of `W₀` to the strict chart, the map of vanishing cycles of the
strict-chart cone system at the isomorphism `(B ⊗ W₀|_X)^nr ≅ B^nr` (`strictBaseLineTensorIso`,
followed by `B^nr ◁ t` and the right unitor) is the twist `vanishingBaseLineTwist` followed by
`Φ(B) ◁ Li^* t`, the inverse unit comparison of `Li^*` and the right unitor. -/
theorem isVanishingBaseLineTrivialization_chart
    (coeff : ∀ {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
      [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
      (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart (endStrictRingHom k) f)))),
      (L(Mod.extendScalars (coefficientMap a (strictChartSpecial (endStrictRingHom k) f)))).obj
          ((chartSpecializationCone Λ f h).functor.obj K) ⟶
        (chartSpecializationCone Λ' f h).functor.obj
          ((L(Mod.extendScalars (coefficientMap a (strictChart (endStrictRingHom k) f)))).obj K))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    IsVanishingBaseLineTrivialization f Λ W₀ (chartConeSystem f h coeff).toMaps B
      (vanishingBaseLineTwist f Λ h W₀ B) := by
  intro t
  unfold vanishingBaseLineTwist
  hkapply @transportMap_comp_rightUnitor using
    chartConeTensorHom_unit_hom₃ Λ f (strictChartPullback Λ (endStrictRingHom k) f B),
    (Functor.Monoidal.εIso L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧)).isIso_inv

end Langlands.Henniart.Laumon
