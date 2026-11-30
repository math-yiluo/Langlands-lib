import Langlands.Sheaf.Equivariant.AnalyticEtaleDerivedCompactTrace
import Langlands.Sheaf.Equivariant.AnalyticEtaleGaloisCompactTrace

/-! # Derived compactly supported trace along an analytic étale Galois cover -/

noncomputable section

universe u v r z w

namespace Langlands.Sheaf.Equivariant.Analytic

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Langlands.Analytic.SaturatedAtlasPresentation
open Langlands.Cohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X Y : LocalizedCategory.{u, v, v} (K := K)} {p : Y ⟶ X}
  {G : Type z} [Group G] [Fintype G] (c : AnalyticGaloisCover G p)
  (R : Type (max u (v + 1) r)) [CommRing R]
  (Lᵧ Lₓ : Type r) [NormedField Lᵧ] [NormedAlgebra K Lᵧ]
  [NormedField Lₓ] [NormedAlgebra K Lₓ]
  [T2Space (localizedSpaceFunctor.obj Y)] [T2Space (localizedSpaceFunctor.obj X)]
  (hY : ∀ y : (localizedFieldPointFunctor Lᵧ).obj Y, EtaleSite.PointAxioms Lᵧ y)
  (hX : ∀ x : (localizedFieldPointFunctor Lₓ).obj X, EtaleSite.PointAxioms Lₓ x)
  (surjY : Function.Surjective (pointProjection Lᵧ Y))
  (surjX : Function.Surjective (pointProjection Lₓ X))
  [HasDerivedCategory.{w} (ModuleCat.{max u (v + 1) r} R)]

private abbrev traceModuleCat (A : Type r) [CommRing A] := ModuleCat.{r} A

local notation "Modules" => traceModuleCat R
local notation "res" => Functor.sheafPushforwardContinuous
  (EtaleSite.postcomposeEtale c.etale_map) Modules (etaleTopology Y) (etaleTopology X)
local notation "sectionTrace" => etaleGaloisCompactTrace c Lᵧ Lₓ hY hX surjY surjX

/-- The relative trace on the bounded-below compact complexes for a finite deck group. -/
def etaleGaloisCompactComplexTrace :
    res ⋙ etaleCompactComplex Lᵧ hY R ⟶ etaleCompactComplex Lₓ hX R :=
  etaleCompactComplexTrace.{u, v, r, w} c.etale_map R Lᵧ Lₓ hY hX sectionTrace

/-- Proper pullback followed by trace multiplies the compact complex by the deck degree. -/
theorem etaleGaloisCompactComplexRestriction_trace :
    etaleCompactComplexRestriction c.etale_map R Lᵧ Lₓ hY hX surjY surjX c.isProperMap ≫
        etaleGaloisCompactComplexTrace c R Lᵧ Lₓ hY hX surjY surjX =
      Fintype.card G • 𝟙 (etaleCompactComplex Lₓ hX R) :=
  etaleCompactComplexRestriction_trace.{u, v, r, w} c.etale_map R Lᵧ Lₓ hY hX surjY surjX
    c.isProperMap (Fintype.card G) sectionTrace
    (etaleGaloisCompactRestriction_trace c Lᵧ Lₓ hY hX surjY surjX)

/-- Trace on ordinary compactly supported étale cohomology, induced by the derived trace. -/
def etaleGaloisCompactCohomologyTrace (d : ℕ) :
    res ⋙ etaleCompactCohomology Lᵧ hY R d ⟶ etaleCompactCohomology Lₓ hX R d :=
  etaleCompactCohomologyTrace.{u, v, r, w} c.etale_map R Lᵧ Lₓ hY hX sectionTrace d

/-- Proper pullback followed by trace multiplies compact cohomology by the deck degree. -/
theorem etaleGaloisCompactCohomologyRestriction_trace (d : ℕ) :
    etaleCompactCohomologyRestriction c.etale_map R Lᵧ Lₓ hY hX surjY surjX c.isProperMap d ≫
        etaleGaloisCompactCohomologyTrace c R Lᵧ Lₓ hY hX surjY surjX d =
      Fintype.card G • 𝟙 (etaleCompactCohomology Lₓ hX R d) :=
  etaleCompactCohomologyRestriction_trace.{u, v, r, w} c.etale_map R Lᵧ Lₓ hY hX surjY surjX
    c.isProperMap (Fintype.card G) sectionTrace
    (etaleGaloisCompactRestriction_trace c Lᵧ Lₓ hY hX surjY surjX) d

end Langlands.Sheaf.Equivariant.Analytic
