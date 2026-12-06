import Langlands.Correspondence.Laumon.VanishingBaseLineGalois

/-!
# Twists of the vanishing cycles of strict charts

For a chart `f : X ⟶ Spec (endRing k)` over the end trait, a dualizable complex `W` on the strict
chart pulled back from a complex `W₀` on `Spec k`, and a complex `B` on `X`, the map
`vanishingBaseLineTwist` is a twist of vanishing cycles in the sense of the predicate
`IsVanishingBaseLineTwist` of `Langlands.Correspondence.Laumon.LocalFourierBaseChange`, for the
maps of vanishing cycles of the strict-chart cone system (`isVanishingBaseLineTwist_chart`): it is
an isomorphism, the third component of a morphism of triangles with the prescribed first two
components, and compatible with the Galois actions.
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

section Twist

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
  (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
    Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))

/-- **Twists of vanishing cycles on strict charts.** For dualizable `W`, `vanishingBaseLineTwist`
satisfies `IsVanishingBaseLineTwist` for the maps of vanishing cycles of the strict-chart cone
system: `isIso_vanishingBaseLineTwist_and_exists` gives the first two clauses and
`vanishingBaseLineTwist_galois` the Galois compatibility. -/
theorem isVanishingBaseLineTwist_chart
    (coeff : ∀ {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
      [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
      (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart (endStrictRingHom k) f)))),
      (L(Mod.extendScalars (coefficientMap a (strictChartSpecial (endStrictRingHom k) f)))).obj
          ((chartSpecializationCone Λ f h).functor.obj K) ⟶
        (chartSpecializationCone Λ' f h).functor.obj
          ((L(Mod.extendScalars (coefficientMap a (strictChart (endStrictRingHom k) f)))).obj K))
    (hW : IsDualizable (strictBaseLine f Λ W₀))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    IsVanishingBaseLineTwist f Λ W₀ (chartConeSystem f h coeff).toMaps hW B
      (vanishingBaseLineTwist f Λ h W₀ B) := by
  have H := isIso_vanishingBaseLineTwist_and_exists f Λ h W₀ hW B
  exact ⟨H.1, H.2, fun σ => vanishingBaseLineTwist_galois f Λ h W₀ coeff hW B σ
    (strictRingGalois_comp_endStrictRingHom σ)⟩

end Twist

end Langlands.Henniart.Laumon
