import Langlands.Sheaf.Equivariant.AnalyticEtaleCompactSheafTrace
import Langlands.Sheaf.Equivariant.AnalyticEtaleDerivedCompactTrace
import Langlands.Sheaf.Equivariant.AnalyticEtaleGaloisSubgroupTrace

/-! # Compact cohomology trace from a common analytic Galois cover -/

noncomputable section

universe u v r z w

namespace Langlands.Sheaf.Equivariant.Analytic

open _root_.CategoryTheory
open Langlands.Analytic.SaturatedAtlasPresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {Y V X : LocalizedCategory.{u, v, v} (K := K)} {p : Y ⟶ X} {q : Y ⟶ V} {f : V ⟶ X}
  {Γ : Type z} [Group Γ] (G : AnalyticGaloisCover Γ p)
  (H : Subgroup Γ) (P : AnalyticGaloisCover H q)
  (hf : etale f) (hp : q ≫ f = p)

include G P hp in
/-- An intermediate arrow of a finite analytic Galois cover is proper on underlying spaces
when the map from the cover to the intermediate space is surjective. -/
theorem isProperMap_of_finiteGaloisFactorization [Finite Γ] :
    IsProperMap (localizedSpaceFunctor.map f) := by
  apply isProperMap_of_comp_of_surj (localizedSpaceFunctor.map q).hom.continuous
    (localizedSpaceFunctor.map f).hom.continuous _ P.surjective
  change IsProperMap (localizedSpaceFunctor.map q ≫ localizedSpaceFunctor.map f)
  rw [← Functor.map_comp, hp]
  exact G.isProperMap

variable (hDeck : ∀ h : H, P.deck h = G.deck (h : Γ)) [Fintype (Γ ⧸ H)]
  (R : Type (max u (v + 1) r)) [CommRing R]
  (Lᵥ Lₓ : Type r) [NormedField Lᵥ] [NormedAlgebra K Lᵥ]
  [NormedField Lₓ] [NormedAlgebra K Lₓ]
  [T2Space (localizedSpaceFunctor.obj V)] [T2Space (localizedSpaceFunctor.obj X)]
  (hV : ∀ y : (localizedFieldPointFunctor Lᵥ).obj V, EtaleSite.PointAxioms Lᵥ y)
  (hX : ∀ x : (localizedFieldPointFunctor Lₓ).obj X, EtaleSite.PointAxioms Lₓ x)
  (surjV : Function.Surjective (pointProjection Lᵥ V))
  (surjX : Function.Surjective (pointProjection Lₓ X))
  [HasDerivedCategory.{w} (ModuleCat.{max u (v + 1) r} R)]

private abbrev traceModules (S : Type r) [CommRing S] := ModuleCat.{r} S
local notation "res" => EtaleSite.restriction (traceModules R) hf
local notation "sheafTrace" => G.subgroupSheafTrace H P hf hp hDeck

/-- The trace from compact sections on the intermediate analytic space to those on the base. -/
def etaleSubgroupCompactSectionsTrace :
    res ⋙ etaleCompactSections Lᵥ hV R ⟶ etaleCompactSections Lₓ hX R :=
  etaleCompactSectionsSheafTrace f R Lᵥ Lₓ hV hX surjV surjX hf sheafTrace

local notation "sectionTrace" => etaleSubgroupCompactSectionsTrace G H P hf hp hDeck R
  Lᵥ Lₓ hV hX surjV surjX

/-- The relative trace on bounded-below compact complexes for an intermediate étale map. -/
def etaleSubgroupCompactComplexTrace :
    res ⋙ etaleCompactComplex Lᵥ hV R ⟶ etaleCompactComplex Lₓ hX R :=
  etaleCompactComplexTrace.{u, v, r, w} hf R Lᵥ Lₓ hV hX sectionTrace

/-- The relative trace on compact cohomology for an intermediate étale map. -/
def etaleSubgroupCompactCohomologyTrace (d : ℕ) :
    res ⋙ etaleCompactCohomology Lᵥ hV R d ⟶ etaleCompactCohomology Lₓ hX R d :=
  etaleCompactCohomologyTrace.{u, v, r, w} hf R Lᵥ Lₓ hV hX sectionTrace d

variable (proper : IsProperMap (localizedSpaceFunctor.map f))

omit [HasDerivedCategory (ModuleCat.{max u (v + 1) r} R)] in
/-- Proper pullback followed by trace multiplies compact sections by the subgroup index. -/
theorem etaleSubgroupCompactSectionsRestriction_trace :
    etaleCompactSectionsRestriction.{u, v, r} hf R Lᵥ Lₓ hV hX surjV surjX proper ≫
        sectionTrace = Fintype.card (Γ ⧸ H) • 𝟙 (etaleCompactSections Lₓ hX R) :=
  etaleCompactSectionsRestriction_sheafTrace f R Lᵥ Lₓ hV hX surjV surjX hf proper
    sheafTrace (Fintype.card (Γ ⧸ H)) (G.unit_comp_subgroupSheafTrace H P hf hp hDeck)

/-- Proper pullback followed by trace multiplies compact complexes by the subgroup index. -/
theorem etaleSubgroupCompactComplexRestriction_trace :
    etaleCompactComplexRestriction.{u, v, r, w} hf R Lᵥ Lₓ hV hX surjV surjX proper ≫
        etaleSubgroupCompactComplexTrace G H P hf hp hDeck R Lᵥ Lₓ hV hX surjV surjX =
      Fintype.card (Γ ⧸ H) • 𝟙 (etaleCompactComplex Lₓ hX R) :=
  etaleCompactComplexRestriction_trace.{u, v, r, w} hf R Lᵥ Lₓ hV hX surjV surjX
    proper (Fintype.card (Γ ⧸ H)) sectionTrace
    (etaleSubgroupCompactSectionsRestriction_trace G H P hf hp hDeck R Lᵥ Lₓ hV hX surjV surjX proper)

/-- Proper pullback followed by trace multiplies compact cohomology by the subgroup index. -/
theorem etaleSubgroupCompactCohomologyRestriction_trace (d : ℕ) :
    etaleCompactCohomologyRestriction.{u, v, r, w} hf R Lᵥ Lₓ hV hX surjV surjX proper d ≫
        etaleSubgroupCompactCohomologyTrace G H P hf hp hDeck R Lᵥ Lₓ hV hX surjV surjX d =
      Fintype.card (Γ ⧸ H) • 𝟙 (etaleCompactCohomology Lₓ hX R d) :=
  etaleCompactCohomologyRestriction_trace.{u, v, r, w} hf R Lᵥ Lₓ hV hX surjV surjX
    proper (Fintype.card (Γ ⧸ H)) sectionTrace
    (etaleSubgroupCompactSectionsRestriction_trace G H P hf hp hDeck R Lᵥ Lₓ hV hX surjV surjX proper) d

end Langlands.Sheaf.Equivariant.Analytic
