import Langlands.Correspondence.Laumon.GeometricPointCoefficientSections
import Langlands.Correspondence.Laumon.NearbyCycleContinuity
import WeilConjectures.TraceFormula.Specialization.TraitNearbyMonoidalTorsion

/-!
# Detecting cohomology sheaves on a separably closed point by their sections

On a separably closed point `Spec F` the cohomology sheaves of a bounded constructible
`ℚ̄_ℓ`-complex are free of finite rank, and the cohomology of its coefficient complex
`RΓ(Spec ℤ, Rπ_* D)` is the module of sections of these sheaves. So a cohomology sheaf vanishes
as soon as the corresponding cohomology of the coefficient complex does.
-/

noncomputable section

universe u

open CategoryTheory Limits MonObj
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] {F : Type u} [CommRing F]

/-- **Cohomology sheaves on a separably closed point are detected by sections.** For a bounded
constructible `ℚ̄_ℓ`-complex `D` on `Spec F`, `F` separably closed, the `n`-th cohomology sheaf of
`D` vanishes when the `n`-th cohomology of its coefficient complex vanishes. -/
theorem isZero_homology_of_isZero_pointSectionsCohomology
    (hF : IsField F) (hsep : letI := hF.toField; IsSepClosed F) {D : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of F))))}
    (hD : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (Spec (.of F))) D) (n : ℤ)
    (h : IsZero (pointSectionsCohomology (Profinite.padicAlgClRingObj ℓ) D n)) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj D) := by
  obtain ⟨r, ⟨e⟩⟩ := isFree_homology_of_boundedConstructible (Profinite.padicAlgClRingObj ℓ)
    (Profinite.PadicAlgCl.isIso_of_ne_zero_end_regular ℓ) hF hsep hD n
  have := nontrivial_Γ_padicAlgClRingObj.{u} ℓ
  let φ := ((pointSectionsCohomologyIso (Profinite.padicAlgClRingObj ℓ) hF hsep D n) ≪≫
      (condensedRingCoefficientSections (Profinite.padicAlgClRingObj ℓ) (Spec (.of F))).mapIso
        e).toLinearEquiv.trans
    (biproductRegularCoefficientSectionsLinearEquiv (Profinite.padicAlgClRingObj ℓ) hF hsep r)
  have hr : r = 0 := by
    by_contra hr
    have := ModuleCat.subsingleton_of_isZero h
    let i : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    have h1 := congrFun (φ.symm.injective (Subsingleton.elim (φ.symm (Pi.single i 1))
      (φ.symm 0))) i
    simp at h1
  subst hr
  exact (Limits.isZero_biproduct_fin_zero _).of_iso e

/-- The form of `isZero_homology_of_isZero_pointSectionsCohomology` for the stalk of a complex on
a strict special fibre at a separably closed point. -/
theorem isZero_homology_leftDerivedUpperStar_of_isZero_pointStalkCohomology
    (hF : IsField F) (hsep : letI := hF.toField; IsSepClosed F)
    {k : Type u} [Field k] {A : Type u} [CommRing A] {ι₀ : A →+* endStrictRing k}
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι₀ f)) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChartSpecial ι₀ f))))
    (x : Spec (.of F) ⟶ strictChartSpecial ι₀ f)
    (hD : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (Spec (.of F))) (L((x)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj C)) (n : ℤ)
    (h : IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) f C x n)) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
      (L((x)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj C)) :=
  isZero_homology_of_isZero_pointSectionsCohomology ℓ hF hsep hD n h

end Langlands.Henniart.Laumon
