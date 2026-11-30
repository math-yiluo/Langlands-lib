import Langlands.Cohomology.DerivedPlusExactSourceComposition
import Langlands.Geometry.Analytic.EtaleSiteExtensionByZero
import Langlands.Sheaf.Equivariant.AnalyticEtaleDerivedProperRestriction

/-! # Derived compactly supported trace along an analytic étale map -/

noncomputable section

universe u v r w

namespace Langlands.Sheaf.Equivariant.Analytic

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Langlands.Analytic.SaturatedAtlasPresentation
open Langlands.Cohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X Y : LocalizedCategory.{u, v, v} (K := K)} {p : Y ⟶ X}
  (hp : etale p)
  (R : Type (max u (v + 1) r)) [CommRing R]
  (Lᵧ Lₓ : Type r) [NormedField Lᵧ] [NormedAlgebra K Lᵧ]
  [NormedField Lₓ] [NormedAlgebra K Lₓ]
  [T2Space (localizedSpaceFunctor.obj Y)] [T2Space (localizedSpaceFunctor.obj X)]
  (hY : ∀ y : (localizedFieldPointFunctor Lᵧ).obj Y, EtaleSite.PointAxioms Lᵧ y)
  (hX : ∀ x : (localizedFieldPointFunctor Lₓ).obj X, EtaleSite.PointAxioms Lₓ x)
  (surjY : Function.Surjective (pointProjection Lᵧ Y))
  (surjX : Function.Surjective (pointProjection Lₓ X))
  [hDerived : HasDerivedCategory.{w} (ModuleCat.{max u (v + 1) r} R)]

private abbrev traceModuleCat (A : Type r) [CommRing A] := ModuleCat.{r} A

local notation "Modules" => traceModuleCat R
local notation "SheafOn" Z => Sheaf (etaleTopology Z) Modules
local notation "res" => Functor.sheafPushforwardContinuous
  (EtaleSite.postcomposeEtale hp) Modules (etaleTopology Y) (etaleTopology X)
local notation "sectionsX" => etaleCompactSections Lₓ hX R
local notation "sectionsY" => etaleCompactSections Lᵧ hY R
local notation "singleX" => DerivedCategory.Plus.singleFunctor (SheafOn X) 0

/-- An analytic étale compact section trace lifts to a morphism of bounded-below
compact complexes because exact étale restriction preserves injectives. -/
def etaleCompactComplexTrace (sectionTrace : res ⋙ sectionsY ⟶ sectionsX) :
    res ⋙ etaleCompactComplex.{u, v, r, w} Lᵧ hY R ⟶
      etaleCompactComplex.{u, v, r, w} Lₓ hX R := by
  letI := etale_hasSheafify.{u, v, r} X R
  letI := etale_hasSheafify.{u, v, r} Y R
  letI := etale_enoughInjectives.{u, v, r} X R
  letI := etale_enoughInjectives.{u, v, r} Y R
  letI := HasDerivedCategory.standard (SheafOn X)
  letI := HasDerivedCategory.standard (SheafOn Y)
  letI := etaleSite_essentiallySmall_points.{u, v, r} Y
  letI := etaleSite_locallySmall_points.{u, v, r} X
  letI := EtaleSite.restriction_preservesInjectiveObjects hp R
  change res ⋙ DerivedPlus.derivedComplex sectionsY ⟶ DerivedPlus.derivedComplex sectionsX
  exact (DerivedPlusExactSource.derivedComplexCompIso res sectionsY).inv ≫
    Functor.whiskerLeft singleX
      (NatTrans.rightDerivedFunctorPlus (F₁ := res ⋙ sectionsY) (F₂ := sectionsX) sectionTrace)

variable (proper : IsProperMap (localizedSpaceFunctor.map p)) (n : ℕ)

/-- A degree law for the composite of the compact section trace and proper pullback
induces the same degree law on bounded-below compact complexes. -/
theorem etaleCompactComplexRestriction_trace (sectionTrace : res ⋙ sectionsY ⟶ sectionsX)
    (degree : etaleCompactSectionsRestriction.{u, v, r} hp R Lᵧ Lₓ hY hX surjY surjX proper ≫
      sectionTrace = n • 𝟙 sectionsX) :
    etaleCompactComplexRestriction.{u, v, r, w} hp R Lᵧ Lₓ hY hX surjY surjX proper ≫
        etaleCompactComplexTrace.{u, v, r, w} hp R Lᵧ Lₓ hY hX sectionTrace =
      n • 𝟙 (etaleCompactComplex.{u, v, r, w} Lₓ hX R) := by
  let := etale_hasSheafify.{u, v, r} X R
  let := etale_hasSheafify.{u, v, r} Y R
  let := etale_enoughInjectives.{u, v, r} X R
  let := etale_enoughInjectives.{u, v, r} Y R
  let := HasDerivedCategory.standard (SheafOn X)
  let := HasDerivedCategory.standard (SheafOn Y)
  let := etaleSite_essentiallySmall_points.{u, v, r} Y
  let := etaleSite_locallySmall_points.{u, v, r} X
  let := EtaleSite.restriction_preservesInjectiveObjects hp R
  let pull := etaleCompactSectionsRestriction.{u, v, r} hp R Lᵧ Lₓ hY hX surjY surjX proper
  change DerivedPlusExactSource.derivedComplexComparison res sectionsX sectionsY pull ≫
      ((DerivedPlusExactSource.derivedComplexCompIso res sectionsY).inv ≫
        Functor.whiskerLeft singleX sectionTrace.rightDerivedFunctorPlus) = _
  rw [DerivedPlusExactSource.derivedComplexComparison_factor, Category.assoc,
    Iso.hom_inv_id_assoc, ← Functor.whiskerLeft_comp, ← NatTrans.rightDerivedFunctorPlus_comp]
  change pull ≫ sectionTrace = n • 𝟙 sectionsX at degree
  rw [degree]
  let W := (Functor.whiskeringLeft (SheafOn X) (DerivedCategory.Plus (SheafOn X))
    (DerivedCategory.Plus Modules)).obj singleX
  change W.map
      (NatTrans.rightDerivedFunctorPlusAddMonoidHom (F₁ := sectionsX) (F₂ := sectionsX)
        (n • 𝟙 sectionsX)) =
    n • 𝟙 (W.obj (Functor.rightDerivedFunctorPlus sectionsX))
  rw [map_nsmul]
  change W.map (n • NatTrans.rightDerivedFunctorPlus (𝟙 sectionsX)) = _
  rw [NatTrans.rightDerivedFunctorPlus_id, Functor.map_nsmul, CategoryTheory.Functor.map_id]

include hDerived in
/-- Trace on ordinary compactly supported étale cohomology, induced by the derived trace. -/
def etaleCompactCohomologyTrace (sectionTrace : res ⋙ sectionsY ⟶ sectionsX) (d : ℕ) :
    res ⋙ etaleCompactCohomology Lᵧ hY R d ⟶ etaleCompactCohomology Lₓ hX R d :=
  Functor.whiskerLeft res (etaleCompactComplexHomologyNatIso.{u, v, r, w} R Lᵧ Y hY d).inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (etaleCompactComplexTrace.{u, v, r, w} hp R Lᵧ Lₓ hY hX sectionTrace)
      (DerivedCategory.Plus.homologyFunctor Modules d) ≫
    (etaleCompactComplexHomologyNatIso.{u, v, r, w} R Lₓ X hX d).hom

/-- The degree law passes from compact complexes to cohomology. -/
theorem etaleCompactCohomologyRestriction_trace (sectionTrace : res ⋙ sectionsY ⟶ sectionsX)
    (degree : etaleCompactSectionsRestriction.{u, v, r} hp R Lᵧ Lₓ hY hX surjY surjX proper ≫
      sectionTrace = n • 𝟙 sectionsX) (d : ℕ) :
    etaleCompactCohomologyRestriction.{u, v, r, w} hp R Lᵧ Lₓ hY hX surjY surjX proper d ≫
        etaleCompactCohomologyTrace.{u, v, r, w} hp R Lᵧ Lₓ hY hX sectionTrace d =
      n • 𝟙 (etaleCompactCohomology Lₓ hX R d) := by
  apply NatTrans.ext
  funext F
  simp only [etaleCompactCohomologyRestriction, etaleCompactCohomologyTrace,
    NatTrans.comp_app, NatTrans.app_nsmul, NatTrans.id_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.assoc, Category.id_comp, Iso.hom_inv_id_app_assoc]
  rw [← Functor.map_comp_assoc]
  have h := congrArg (fun τ => NatTrans.app τ F)
    (etaleCompactComplexRestriction_trace.{u, v, r, w} hp R Lᵧ Lₓ hY hX surjY surjX
      proper n sectionTrace degree)
  simp only [NatTrans.comp_app, NatTrans.app_nsmul, NatTrans.id_app] at h
  rw [h, Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp,
    Preadditive.comp_nsmul, Category.id_comp, Iso.inv_hom_id_app]

end Langlands.Sheaf.Equivariant.Analytic
