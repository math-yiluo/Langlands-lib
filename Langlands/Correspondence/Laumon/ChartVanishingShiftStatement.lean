import Langlands.Correspondence.Laumon.LocalFourierComparison
import Langlands.Correspondence.Laumon.ChartConeActionLaws
import Langlands.Correspondence.Laumon.StrictTraitGenericWeaklyEtaleProof
import Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction

/-!
# Shift comparison of the chosen vanishing cycles compatible with the arithmetic action

The statement `ChartVanishingShiftStatement` asserts, for a strict chart, a complex `B` on the
chart and an even integer `n`, a comparison `θ : Φ((B^nr)[n]) ⟶ Φ(B^nr)[n]` of the chosen vanishing
cycles with the shift in the sense of `IsChartVanishingShift`, which intertwines the arithmetic
actions transported from the functorial specialization cone: the action on `Φ((B[n])^nr)` and the
shift by `[n]` of the action on `Φ(B^nr)`, through the shift compatibilities of the derived
pullbacks along the projection of the strict chart and along the Galois automorphism of the special
fibre.

The shift is even because Mathlib's shift of triangles `Triangle.shiftFunctor` multiplies the
arrows by `(-1)^n`, while `IsChartVanishingShift` prescribes the unsigned shift compatibilities of
`Li^*` and of the nearby cycles as the first two components. For odd `n` the first square would
force the specialization map to equal its negative, which fails in general.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.CategoryTheory (FunctorialCone)

/-- **Shift comparison of the chosen vanishing cycles compatible with the action.** For every
strict chart `f : X ⟶ Spec A` over `ι : A →+* endStrictRing k`, every complex `B` on `X` and every
even `n : ℤ`, there is a comparison `θ : Φ((B^nr)[n]) ⟶ Φ(B^nr)[n]` satisfying
`IsChartVanishingShift` such that, for every `σ` fixing `ι`, with `Φ(cs)` the map of the chosen
vanishing cycles induced by the shift compatibility `cs : (B[n])^nr ⟶ (B^nr)[n]` of the derived
pullback along the projection of the strict chart, and with the actions transported from the
functorial specialization cone,
`L(s_σ)^* (Φ(cs) ≫ θ) ≫ (shift compatibility of L(s_σ)^*) ≫ act(B)[n] = act(B[n]) ≫ Φ(cs) ≫ θ`.
The shift `n` is even, so that the sign `(-1)^n` of the shifted triangle is `1`. -/
def ChartVanishingShiftStatement : Prop :=
  ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) (n : ℤ), Even n →
    ∃ θ : chartVanishingCycles Λ f ((strictChartPullback Λ ι f B) ⟦n⟧) ⟶
        (chartVanishingCycles Λ f (strictChartPullback Λ ι f B)) ⟦n⟧,
      IsChartVanishingShift Λ f (strictChartPullback Λ ι f B) n θ ∧
      ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
            ((chartSpecializationCone Λ f strictTraitGenericPointsWeaklyEtale).transportMap
              (chartVanishingTriangle_distinguished Λ (ι := ι) f)
              ((L((strictChartProjection ι f)^*⟦Λ⟧).commShiftIso n).hom.app B) ≫ θ) ≫
          (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).commShiftIso n).hom.app _ ≫
          ((chartSpecializationCone Λ f strictTraitGenericPointsWeaklyEtale).transportHom
            (chartVanishingTriangle_distinguished Λ (ι := ι) f)
            (chartSpecializationCone Λ f strictTraitGenericPointsWeaklyEtale)
            (chartVanishingTriangle_distinguished Λ (ι := ι) f)
            L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
            (chartActTriangle Λ f strictTraitGenericPointsWeaklyEtale B σ hσ).hom₃) ⟦n⟧' =
        (chartSpecializationCone Λ f strictTraitGenericPointsWeaklyEtale).transportHom
            (chartVanishingTriangle_distinguished Λ (ι := ι) f)
            (chartSpecializationCone Λ f strictTraitGenericPointsWeaklyEtale)
            (chartVanishingTriangle_distinguished Λ (ι := ι) f)
            L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
            (chartActTriangle Λ f strictTraitGenericPointsWeaklyEtale (B⟦n⟧) σ hσ).hom₃ ≫
          (chartSpecializationCone Λ f strictTraitGenericPointsWeaklyEtale).transportMap
            (chartVanishingTriangle_distinguished Λ (ι := ι) f)
            ((L((strictChartProjection ι f)^*⟦Λ⟧).commShiftIso n).hom.app B) ≫ θ

end Langlands.Henniart.Laumon
