import Langlands.Correspondence.Laumon.NearbyCycles
import Langlands.AlgebraicGeometry.StrictLocalizationWeaklyEtale
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.WeaklyEtale

/-!
# The restriction of the nearby stalk to the strict localization is invertible

For a geometric point `x` of the special fibre `X^nr_s` of the chart `X^nr` over the strict
target trait, with image the geometric point `x ≫ i` of `X^nr` (`i : X^nr_s ⟶ X^nr` the
projection of the special fibre), the canonical restriction `strictNearbyStalkRestriction` from
the stalk of the nearby cycles at `x` to the germ at the closed point of the strict localization
of `X^nr` at `x ≫ i` of the direct image from the strict-local geometric generic fibre is an
isomorphism, for every commutative condensed coefficient ring and every complex.

The restriction is a composite of isomorphisms of pullbacks and of the pullback along the closed
point of the base change map of the cartesian square formed by the strict localization
`p : X^nr_(x) ⟶ X^nr`, the projection `j : X^nr_η̄ ⟶ X^nr` from the geometric generic fibre of
the nearby-cycles model (induced by the factorization `Spec Ω_s ⟶ Spec K^nr ⟶ S^nr`) and their
fibre product. The strict localization is weakly étale
(`AlgebraicGeometry.Scheme.weaklyEtale_strictLocalizationToBase'`), hence so is its base change,
and the base change map is invertible by weakly étale base change
(`AlgebraicGeometry.ProEtale.CondensedRing.isIso_baseChangeMap_of_weaklyEtale`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
  {F : Type u} [Field F] [IsSepClosed F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
  (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))

/-- The restriction of the nearby stalk at a geometric point of the special fibre to the germ at
the closed point of the strict localization is an isomorphism. -/
theorem isIso_strictNearbyStalkRestriction : IsIso (strictNearbyStalkRestriction Λ x B) := by
  have hp : WeaklyEtale (Scheme.strictLocalizationToBase (strictChartPoint ι f x)) :=
    Scheme.weaklyEtale_strictLocalizationToBase' _
  have hb : WeaklyEtale (pullback.snd (Scheme.strictLocalizationToBase (strictChartPoint ι f x))
      (traitNearbyModel ι f).j) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @WeaklyEtale)
      (IsPullback.of_hasPullback _ _) hp
  have h := isIso_baseChangeMap_of_weaklyEtale Λ (IsPullback.of_hasPullback
    (Scheme.strictLocalizationToBase (strictChartPoint ι f x)) (traitNearbyModel ι f).j).flip
  dsimp only [strictNearbyStalkRestriction]
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ ?_))
  · exact NatIso.isIso_app_of_isIso _ _
  · exact NatIso.isIso_app_of_isIso _ _
  · refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    refine @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ ?_ _
    exact h
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _
      (@Functor.map_isIso _ _ _ _ _ _ _ _ (NatIso.isIso_app_of_isIso _ _))

end Langlands.Henniart.Laumon
