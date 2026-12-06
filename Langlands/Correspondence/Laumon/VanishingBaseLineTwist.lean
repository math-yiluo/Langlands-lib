import Langlands.Correspondence.Laumon.ChartConeTensor
import Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement
import Langlands.CategoryTheory.DerivedConeTensorTriangle
import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle
import Langlands.Correspondence.Laumon.NearbyCyclesTwistInverse
import Langlands.Tactic.KernelCongr

/-!
# Twists of the vanishing cycles of a strict chart by complexes from the base

Let `f : X ⟶ Spec (endRing k)` be a chart over the end trait of a field `k`, `B` a complex on `X`
and `W₀` a complex on `Spec k`, with pullback `W = strictBaseLine f Λ W₀` to the strict chart. The
comparison `chartConeTensorHom` of the cone triangles of specialization with tensor products gives,
through `DerivedTensorCone.tensorTwist`, the map of vanishing cycles
`vanishingBaseLineTwist : Φ(B ⊗ W₀|_X) ⟶ Φ(B) ⊗ Li^* W`. When `W` is dualizable it is an
isomorphism and the third component of a morphism of vanishing-cycles triangles whose first
component is `specialBaseLineTensorIso` and whose second component is the twist of nearby cycles
`nearbyBaseLineTwist` (`isIso_vanishingBaseLineTwist_and_exists`). The vanishing-cycles triangle is
the specialization triangle of SGA 7 XIII (2.1.2.4); the twist is an internal consequence of the
cone construction and the projection formula.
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

variable (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})

/-- For the nearby-cycles model of the strict chart and dualizable `W`, the inverse of the twist
of nearby cycles with `e = Iso.refl` is the tensorator of `Li^*`, followed by `Li^*` of the
projection morphism of `Lj^* ⊣ Rj_*` at `(Lj^* K, W)` and of `Rj_*` of the tensorator of
`Lj^*`. -/
theorem traitNearbyCyclesTwistIso_refl_inv_eq
    {W : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel (endStrictRingHom k) f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel (endStrictRingHom k) f).total))} (hW : IsDualizable W)
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel (endStrictRingHom k) f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel (endStrictRingHom k) f).total))) :
    Functor.LaxMonoidal.μ L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧)
          (R(((traitNearbyModel (endStrictRingHom k) f).j)_*⟦Λ⟧).obj (L(((traitNearbyModel (endStrictRingHom k) f).j)^*⟦Λ⟧).obj K)) W ≫
        L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).map
          ((Adjunction.derivedAdjunction
              (upperStarLowerStarAdjunction Λ (traitNearbyModel (endStrictRingHom k) f).j)).projectionMorphism
              (L(((traitNearbyModel (endStrictRingHom k) f).j)^*⟦Λ⟧).obj K) W ≫
            R(((traitNearbyModel (endStrictRingHom k) f).j)_*⟦Λ⟧).map (Functor.LaxMonoidal.μ L(((traitNearbyModel (endStrictRingHom k) f).j)^*⟦Λ⟧) K W)) =
      ((traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ hW (Iso.refl _) K).inv := by
  hkapply @Functor.comp_map_comp_map_eq_of_whiskerLeft_refl using
    nearbyCyclesTwistIso_inv_eq Λ (traitNearbyModel (endStrictRingHom k) f) hW (Iso.refl _) K

/-- The second component of `chartConeTensorHom`, for dualizable `W`, is the inverse of the twist
of nearby cycles. -/
theorem chartConeTensorHom_hom₂_eq
    {W : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart (endStrictRingHom k) f)))} (hW : IsDualizable W)
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart (endStrictRingHom k) f)))) :
    (((chartConeTensorHom Λ (ι := endStrictRingHom k) f).app K).app W).hom₂ ≫
        (chartConeTriangleπ₂Iso Λ (ι := endStrictRingHom k) f h).hom.app (K ⊗ W) =
      (chartConeTriangleπ₂Iso Λ (ι := endStrictRingHom k) f h).hom.app K ▷
          L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj W ≫
        ((traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ hW (Iso.refl _) K).inv := by
  hkapply @eq_comp_of_eq_comp_of_eq using chartConeTensorHom_hom₂ Λ f h K W,
    traitNearbyCyclesTwistIso_refl_inv_eq f Λ hW K

variable (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
    Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))

/-- **The twist of vanishing cycles by a complex from the base**,
`Φ(B ⊗ W₀|_X) ⟶ Φ(B) ⊗ Li^* W`. -/
def vanishingBaseLineTwist
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    vanishingCycles Λ (ι := endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀) ⟶
      vanishingCycles Λ (ι := endStrictRingHom k) f B ⊗
        L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀) :=
  tensorTwist (chartConeTriangleπ₁Iso Λ f) (chartConeTriangleπ₂Iso Λ f h)
    (chartConeTriangle_mor₁ Λ f h) (chartVanishingTriangle_distinguished Λ f)
    (chartConeTensorHom Λ (ι := endStrictRingHom k) f)
    (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
    (strictBaseLineTensorIso f Λ W₀ B).hom

/-- **The twist of vanishing cycles is a morphism of triangles.** For dualizable `W` on the strict
chart, the map
`vanishingBaseLineTwist` is an isomorphism, and it is the third component of a morphism from the
vanishing-cycles triangle of `B ⊗ W₀|_X` to the vanishing-cycles triangle of `B` tensored with
`Li^* W`, whose first component is `specialBaseLineTensorIso` and whose second component is the
twist of nearby cycles. -/
theorem isIso_vanishingBaseLineTwist_and_exists (hW : IsDualizable (strictBaseLine f Λ W₀))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    IsIso (vanishingBaseLineTwist f Λ h W₀ B) ∧
      ∃ φ : chartVanishingTriangle Λ (ι := endStrictRingHom k) f
            (strictChartPullback Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀)) ⟶
          vanishingBaseLineTensorTriangle f Λ W₀ B,
        φ.hom₁ = (specialBaseLineTensorIso f Λ W₀ B).hom ∧
          φ.hom₂ = (nearbyBaseLineTwist f Λ W₀ hW B).hom ∧
            φ.hom₃ = vanishingBaseLineTwist f Λ h W₀ B := by
  have H := isIso_tensorTwist_and_comm (chartConeTriangleπ₁Iso Λ f)
    (chartConeTriangleπ₂Iso Λ f h) (chartConeTriangle_mor₁ Λ f h)
    (chartVanishingTriangle_distinguished Λ f) (chartConeTensorHom Λ (ι := endStrictRingHom k) f)
    (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
    (strictBaseLineTensorIso f Λ W₀ B)
    (Functor.Monoidal.μIso L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧)
      (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀))
    ((traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ hW (Iso.refl _)
      (strictChartPullback Λ (endStrictRingHom k) f B)).symm
    (by kexact chartConeTensorHom_hom₁ Λ (ι := endStrictRingHom k) f
          (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀))
    (by kexact chartConeTensorHom_hom₂_eq f Λ h hW (strictChartPullback Λ (endStrictRingHom k) f B))
  refine ⟨by kexact H.1, Triangle.homMk _ _ (specialBaseLineTensorIso f Λ W₀ B).hom
    (nearbyBaseLineTwist f Λ W₀ hW B).hom (vanishingBaseLineTwist f Λ h W₀ B) ?_ ?_ ?_,
    rfl, rfl, rfl⟩
  · kexact H.2.1
  · kexact H.2.2.1
  · kexact H.2.2.2

end Twist

end Langlands.Henniart.Laumon
