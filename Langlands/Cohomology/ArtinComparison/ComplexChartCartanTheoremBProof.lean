import Langlands.Cohomology.ArtinComparison.ComplexChartCartanTheoremB
import Langlands.Cohomology.ArtinComparison.ComplexChartCoordinates
import Langlands.Cohomology.ArtinComparison.ComplexChartHolomorphicExhaustion
import Langlands.Cohomology.ArtinComparison.ComplexChartSectionsDifference

/-! # Proof of Cartan's Theorem B on a holomorphically convex chart open -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Langlands.AlgebraicGeometry.PointManifold
open Langlands.Cohomology.OpenMayerVietoris
open Langlands.Cohomology.TopologicalDerivedSections

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false in
/-- Cartan's Theorem B for the published holomorphic ring sheaf and its ordinary cohomology. -/
theorem complexChartCartanTheoremB : ComplexChartCartanTheoremBStatement := by
  intro Y d c U hU hconvex F hF q
  let _ := hF
  obtain ⟨K, hK⟩ := exists_compactExhaustion_fixed_complexHolomorphicHull c hU hconvex
  let C := complexChartSectionCoordinates c hU
  have hfixed (n : ℕ) :
      coordinateHolomorphicHull (fun x : U => complexPointChart c x.val) (K n) = K n :=
    coordinateHolomorphicHull_fixed_of_complexHolomorphicHull c hU (hK n)
  let I := injectiveResolution ((analyticModuleToComplexSheaf C).obj F)
  have hzero : IsZero ((ordinaryCohomology (TopCat.of U) ℂ (q + 1)).obj
      ((analyticModuleToComplexSheaf C).obj F)) :=
    isZero_ordinaryCohomology_of_compactExhaustion I K
      (fun n p => cohomologyVanishesNear_coordinateHolomorphicHull C F I
        (K.isCompact n) (hfixed n) p)
      (exists_sections_sub_of_hullExhaustion C F K hfixed) q
  change IsZero ((ordinaryCohomology (TopCat.of U) ℂ (q + 1)).obj
    ((complexAnalyticModuleOnToComplexSheaf Y U).obj F))
  simpa only [C, analyticModuleToComplexSheaf_complexChart] using hzero

end Langlands.Cohomology.ArtinComparison
