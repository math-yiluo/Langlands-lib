import Langlands.Cohomology.DerivedExactComposition
import Langlands.Sheaf.Equivariant.AnalyticEtaleCompactGlobal
import Langlands.Sheaf.Equivariant.TwistedExactGlobalComplex

/-! # The compact and ordinary étale complexes of a compact analytic space -/

noncomputable section

universe u v uL w

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Sheaf.Equivariant.Analytic

open CategoryTheory CategoryTheory.Limits
open Langlands.Analytic Langlands.Analytic.SaturatedAtlasPresentation Langlands.Cohomology

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

section Global

variable (X : LocalizedCategory.{u, v, v} (K := K))
  (R : Type (max u (v + 1) uL)) [CommRing R]
  [HasDerivedCategory.{w} (ModuleCat.{max u (v + 1) uL} R)]

/-- Ordinary global sections of module sheaves, derived in the bounded-below category. -/
def etaleGlobalComplex :
    Sheaf (etaleTopology X) (ModuleCat.{max u (v + 1) uL} R) ⥤
      DerivedCategory.Plus (ModuleCat.{max u (v + 1) uL} R) :=
  letI := etale_hasSheafify.{u, v, uL} X R
  letI := etale_enoughInjectives.{u, v, uL} X R
  letI := HasDerivedCategory.standard (Sheaf (etaleTopology X) (ModuleCat.{max u (v + 1) uL} R))
  TwistedOver.sheafSectionsComplex (etaleTopology X) R (etaleSelf X)

/-- In degree `d`, the global complex computes ordinary analytic étale cohomology. -/
def etaleGlobalComplexHomologyIso
    (F : Sheaf (etaleTopology X) (ModuleCat.{max u (v + 1) uL} R)) (d : ℕ) :
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{max u (v + 1) uL} R) d).obj
      ((etaleGlobalComplex.{u, v, uL, w} X R).obj F) ≅
      (etaleCohomology.{u, v, uL} X R d).obj F :=
  letI := etale_hasSheafify.{u, v, uL} X R
  letI := etale_enoughInjectives.{u, v, uL} X R
  letI := HasDerivedCategory.standard (Sheaf (etaleTopology X) (ModuleCat.{max u (v + 1) uL} R))
  TwistedOver.sheafSectionsComplexHomologyIso (etaleTopology X) R (etaleSelf X) F d

end Global

variable {X : LocalizedCategory.{u, v, v} (K := K)}
  (L : Type uL) [NormedField L] [NormedAlgebra K L]
  (h : ∀ x : (localizedFieldPointFunctor L).obj X, EtaleSite.PointAxioms L x)
  (R : Type (max u (v + 1) uL)) [CommRing R]
  [HasDerivedCategory.{w} (ModuleCat.{max u (v + 1) uL} R)]

/-- The compact-support inclusion induces an isomorphism of bounded-below derived
complexes on a compact space with a geometric point lying over every point. -/
def etaleCompactGlobalComplexIso
    [CompactSpace (localizedSpaceFunctor.obj X)]
    (hX : Function.Surjective (pointProjection L X)) :
    etaleCompactComplex L h R ≅ etaleGlobalComplex.{u, v, uL, w} X R := by
  letI := etale_hasSheafify.{u, v, uL} X R
  letI := etale_enoughInjectives.{u, v, uL} X R
  letI := HasDerivedCategory.standard (Sheaf (etaleTopology X) (ModuleCat.{max u (v + 1) uL} R))
  exact Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
    (DerivedPlus.derivedComplexCongr (etaleCompactSectionsIsoOfCompactSpace L h R hX))

end Langlands.Sheaf.Equivariant.Analytic
