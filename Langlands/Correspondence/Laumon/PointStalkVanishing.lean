import Langlands.Correspondence.Laumon.PointStalkHom
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.SepClosedProjective
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FinitelyPresentedStalk
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleStratum
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.HomologyCoherence
import WeilConjectures.CategoryTheory.DerivedCategory.ProjectiveSingleCoyoneda

/-!
# Vanishing of stalk cohomology at a separably closed point

At a point `x : Spec F ⟶ S` of a strict special fibre with `F` separably closed, the `n`-th
cohomology `pointStalkCohomology` of the stalk coefficient complex of a complex `C` vanishes when
the `n`-th cohomology sheaf of `C` vanishes (`isZero_pointStalkCohomology`). The regular module on
the pro-étale site of `Spec F` is projective (weil-conjectures), so morphisms out of its shifts
only see one cohomology sheaf.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {F : Type u} [CommRing F]

/-- On a separably closed point `Spec F`, with `π : Spec F ⟶ Spec ℤ`, a morphism
`Lπ^*(Λ[-n]) ⟶ P` is zero when the `n`-th cohomology sheaf of `P` is zero. -/
theorem subsingleton_hom_specZUnitShift (hF : IsField F)
    (hsep : letI := hF.toField; IsSepClosed F) (n : ℤ)
    (P : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F)))))
    (hP : IsZero ((DerivedCategory.homologyFunctor _ n).obj P)) :
    Subsingleton (L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n) ⟶ P) := by
  let := hF.toField
  have : Projective (Mod.regular (condensedRingObj Λ (Spec (.of F)))) :=
    projective_regular_of_isSepClosed (k := F) _
  let A := (DerivedCategory.singleFunctor _ 0).obj (Mod.regular (condensedRingObj Λ (Spec (.of F))))
  let e : L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n) ≅ (shiftFunctor _ (-n)).obj A :=
    ((L((toSpecZ (Spec (.of F)))^*⟦Λ⟧)).commShiftIso (-n)).app _ ≪≫
      (shiftFunctor _ (-n)).mapIso (leftDerivedUpperStarSingleIso Λ _ _ ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso (upperStarObjRegularIso Λ _))
  have h₀ : Subsingleton (Mod.regular (condensedRingObj Λ (Spec (.of F))) ⟶
      (DerivedCategory.homologyFunctor _ n).obj P) :=
    ⟨fun a b => hP.eq_of_tgt a b⟩
  have h₁ : Subsingleton (A ⟶ (shiftFunctor _ n).obj P) := by
    let i := (DerivedCategory.shiftFunctorCompPreadditiveCoyonedaObjSingleFunctorZeroIso
      (Mod.regular (condensedRingObj Λ (Spec (.of F)))) n).app P
    exact ⟨fun a b => i.addCommGroupIsoToAddEquiv.injective (@Subsingleton.elim _ h₀ _ _)⟩
  refine ⟨fun a b => ?_⟩
  rw [← cancel_epi e.inv]
  apply (shiftFunctor _ n).map_injective
  have := (shiftFunctorCompIsoId _ (-n) n (neg_add_cancel n)).app A
  rw [← cancel_epi this.inv]
  exact h₁.elim _ _

/-- **Stalks at a separably closed point see the cohomology sheaves.** For a point
`x : Spec F ⟶ S` of the strict special fibre with `F` separably closed, the `n`-th cohomology of
the stalk coefficient complex of `C` at `x` vanishes when the `n`-th cohomology sheaf of `C`
vanishes. -/
theorem isZero_pointStalkCohomology {A : Type u} [CommRing A] {k : Type u} [Field k]
    {ι : A →+* endStrictRing k} {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    (hF : IsField F) (hsep : letI := hF.toField; IsSepClosed F)
    (x : Spec (.of F) ⟶ strictChartSpecial ι f) (n : ℤ)
    (hC : IsZero ((DerivedCategory.homologyFunctor _ n).obj C)) :
    IsZero (pointStalkCohomology Λ f C x n) := by
  have hP : IsZero ((DerivedCategory.homologyFunctor _ n).obj (L((x)^*⟦Λ⟧).obj C)) :=
    IsZero.of_iso (Functor.map_isZero ((x)^*⟦Λ⟧) hC)
      ((leftDerivedUpperStarHomologyIso Λ x n).app C).symm
  have := subsingleton_hom_specZUnitShift Λ hF hsep n _ hP
  have : Subsingleton (pointStalkCohomology Λ f C x n) :=
    (pointSectionsHomEquiv Λ n (L((x)^*⟦Λ⟧).obj C)).toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end Langlands.Henniart.Laumon
