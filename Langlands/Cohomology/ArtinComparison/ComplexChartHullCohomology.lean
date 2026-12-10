import Langlands.Cohomology.ArtinComparison.ComplexChartHullGraph
import Langlands.Cohomology.AnalyticCohomologyComparison
import Langlands.Cohomology.ComplexBoxCohomology
import Langlands.Cohomology.OpenCoherentRestriction

/-! # Finite generation and acyclicity near compact holomorphic hulls -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace Topology
open Langlands.Cohomology.OpenMayerVietoris
open Stacks.SheafOfModules

namespace Langlands.Cohomology

section Generators

variable {X Y : TopCat.{0}} {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]
  {e : X → ι → ℂ} {d : Y → η → ℂ} {O : X.Sheaf CommRingCat.{0}}
  {A : Y.Sheaf CommRingCat.{0}} (G : AnalyticGraph (κ := κ) e d)
  (C : AnalyticSectionCoordinates O e) (D : AnalyticSectionCoordinates A d)

local notation "R" => LocallyFreeRank.toRingSheaf X O

set_option backward.isDefEq.respectTransparency false in
/-- Generating sections of an analytic direct image generate the original module on the
inverse image of the open supporting the row. -/
theorem AnalyticGraph.epi_freeToOver_of_modulePushforward
    (M : SheafOfModules.{0} R) {U : Opens Y} {m : Type} [Fintype m]
    (u : m → ToType ((G.modulePushforward C D M).val.obj (op U)))
    [Epi (freeToOver (G.modulePushforward C D M) u)] :
    Epi (freeToOver M (U := G.preimage U) (fun j => u j)) := by
  let P := G.modulePushforward C D M
  apply epi_freeToOver M
  intro W a s x hx
  let L := G.liftOpen C D (U := U) W
  let l : L ⟶ U := homOfLE inf_le_left
  have hL : G.preimage L = W := G.preimage_liftOpen C D a.le
  let l' : G.preimage L ⟶ W := homOfLE hL.le
  have hxL : G.map x ∈ L := ⟨a.le hx, x, hx, (G.base_apply_map x).symm⟩
  obtain ⟨N, b, hxN, r, hr⟩ := generates_of_epi P u l (res M l' s) _ hxL
  let b' : G.preimage N ⟶ G.preimage L := (Opens.map G.map).map b
  refine ⟨G.preimage N, b' ≫ l', hxN, (fun j => G.restrictSection C D N (r j)), ?_⟩
  rw [← res_res]
  change res M b' (res M l' s) = ∑ j, G.restrictSection C D N (r j) •
    res M ((Opens.map G.map).map (b ≫ l)) (u j)
  exact hr

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A generating row on an open subspace gives a generating row on its image open. -/
theorem epi_freeToOver_openImage (M : SheafOfModules.{0} R) (G : Opens X)
    {U : Opens G} {m : Type} [Fintype m]
    (u : m → ToType (((G.sheafOfModulesEquivOver R).functor.obj (M.over G)).val.obj (op U)))
    [Epi (freeToOver ((G.sheafOfModulesEquivOver R).functor.obj (M.over G)) u)] :
    Epi (freeToOver M (U := G.isOpenEmbedding.functor.obj U) (fun j => u j)) := by
  let M' := (G.sheafOfModulesEquivOver R).functor.obj (M.over G)
  let E := G.isOpenEmbedding.functor
  apply epi_freeToOver M
  intro W a s x hx
  let W' := (Opens.map (Opens.inclusion' G)).obj W
  have hW : W ≤ G := a.le.trans (by rintro _ ⟨y, _, rfl⟩; exact y.property)
  have he : E.obj W' = W := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y, hW hy⟩, hy, rfl⟩
  let a' : W' ⟶ U := homOfLE (by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := a.le (show y.val ∈ W from hy)
    exact (Subtype.ext hzy : z = y) ▸ hz)
  let s' : ToType (M'.val.obj (op W')) := res M (homOfLE he.le) s
  obtain ⟨N, b, hxN, r, hr⟩ := generates_of_epi M' u a' s' ⟨x, hW hx⟩ hx
  let c : E.obj N ⟶ W := E.map b ≫ homOfLE he.le
  refine ⟨E.obj N, c, ⟨⟨x, hW hx⟩, hxN, rfl⟩, (fun j => r j), ?_⟩
  rw [← res_res]
  change res M (E.map b) s' = ∑ j, (r j : ToType ((R).obj.obj (op (E.obj N)))) •
    res M (E.map (b ≫ a')) (u j)
  exact hr

end Generators

namespace ArtinComparison

namespace ChartHullGraph

variable {X : TopCat.{0}} {d : ℕ} {e : X → Fin d → ℂ} {K V : Set X}
  {O : X.Sheaf CommRingCat.{0}} (G : ChartHullGraph e K V)

/-- Analytic sections in the coordinates of the graph's ambient polydisc. -/
abbrev ambientCoords :=
  (affineAnalyticSectionCoordinates (d + G.dim)).restrict (affineOpenPolydisc G.radius)

abbrev ambientRings := LocallyFreeRank.toRingSheaf (TopCat.of (affineOpenPolydisc G.radius))
  ((affineOpenPolydisc G.radius).sheafRestrict.obj (AnalyticSpace.sheafKn ℂ (d + G.dim)))

theorem isCoherent_ambientUnit : IsCoherent (SheafOfModules.unit.{0} G.ambientRings) :=
  isCoherent_structure_of_analyticSectionCoordinates G.ambientCoords

/-- The box has simultaneous finite generation and positive-degree vanishing after
shrinking for each coherent analytic module on the ambient polydisc. -/
theorem finiteGeneratorsNear_and_cohomologyVanishesNear_box
    (M : SheafOfModules.{0} G.ambientRings) [IsCoherent M]
    (I : InjectiveResolution ((analyticModuleToComplexSheaf G.ambientCoords).obj M)) :
    HasFiniteGeneratorsNear M G.box ∧ ∀ q : ℕ, CohomologyVanishesNear I (q + 1) G.box := by
  have : IsCoherent (SheafOfModules.unit.{0} G.ambientRings) := G.isCoherent_ambientUnit
  exact finiteGeneratorsNear_and_cohomologyVanishesNear_complexBox G.ambientCoords M I
    G.neg_boxBound_le G.box_subset_range

variable (C : AnalyticSectionCoordinates O e)

local notation "R" => LocallyFreeRank.toRingSheaf X O

private abbrev sourceModule (M : SheafOfModules.{0} R) :=
  (G.source.sheafOfModulesEquivOver R).functor.obj (M.over G.source)

private abbrev ambientModule (M : SheafOfModules.{0} R) :=
  G.graph.modulePushforward (C.restrict G.source) G.ambientCoords (G.sourceModule M)

private theorem coherent_ambientModule (M : SheafOfModules.{0} R) [IsCoherent M] :
    IsCoherent (G.ambientModule C M) := by
  exact @AnalyticGraph.isCoherent_modulePushforward _ _ _ _ _ _ _ _ _ _ _ _
    G.graph (C.restrict G.source) G.ambientCoords G.isClosed_range (G.sourceModule M)
    (isCoherent_openRestriction R M G.source)

private theorem subset_image_preimage_box :
    K ⊆ (Subtype.val : G.source → X) '' (G.graph.map ⁻¹' G.box) :=
  fun x hx => ⟨⟨x, G.subset_source hx⟩, G.map_mem_box hx, rfl⟩

include G C in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting the generators on the box supplies generators near the original compact. -/
theorem hasFiniteGeneratorsNear (M : SheafOfModules.{0} R) [IsCoherent M] :
    HasFiniteGeneratorsNear M K := by
  let N := G.ambientModule C M
  have : IsCoherent N := G.coherent_ambientModule C M
  let I := injectiveResolution ((analyticModuleToComplexSheaf G.ambientCoords).obj N)
  obtain ⟨B, hB, m, hm, u, hu⟩ :=
    (G.finiteGeneratorsNear_and_cohomologyVanishesNear_box N I).1
  let W := G.graph.preimage B
  have : Epi (freeToOver (G.sourceModule M) (U := W) (fun j => u j)) :=
    G.graph.epi_freeToOver_of_modulePushforward (C.restrict G.source) G.ambientCoords _ u
  refine ⟨G.source.isOpenEmbedding.functor.obj W, ?_, m, hm, (fun j => u j),
    epi_freeToOver_openImage M G.source (fun j => u j)⟩
  intro x hx
  refine ⟨⟨x, G.subset_source hx⟩, ?_, rfl⟩
  exact hB (G.map_mem_box hx)

include G in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- If a class is defined on a neighborhood that contains the graph source, it
vanishes after shrinking around the compact hull. -/
theorem cohomologyClassVanishesNear (M : SheafOfModules.{0} R) [IsCoherent M]
    (I : InjectiveResolution ((analyticModuleToComplexSheaf C).obj M)) {q : ℕ}
    {W : Opens X} (hW : V ⊆ (W : Set X)) (a : H I (q + 1) W) :
    CohomologyClassVanishesNear I a K := by
  let T := G.sourceModule M
  let N := G.ambientModule C M
  have : IsCoherent N := G.coherent_ambientModule C M
  let I₀ := OpenRestriction.restrictResolution ℂ I G.source
  let I₁ : InjectiveResolution ((analyticModuleToComplexSheaf (C.restrict G.source)).obj T) :=
    retargetInjectiveResolution I₀ (analyticModuleToComplexSheaf_openRestrictionIso C M G.source)
  let hind := (G.graph.isEmbedding_map (C.restrict G.source) G.ambientCoords).isInducing
  let I₂ := closedImageResolution I₁ G.graph.map hind G.isClosed_range
  let I₃ := retargetInjectiveResolution I₂
    (G.graph.analyticModuleToComplexSheaf_modulePushforwardIso
      (C.restrict G.source) G.ambientCoords T)
  have hbox := (G.finiteGeneratorsNear_and_cohomologyVanishesNear_box N I₃).2 q
  let L := G.graph.map ⁻¹' G.box
  have hL : CohomologyVanishesNear I₁ (q + 1) L :=
    cohomologyVanishesNear_preimage_of_closedImage I₁ _ hind G.isClosed_range _ hbox
  let S := (Subtype.val : G.source → X) '' L
  have hSG : S ⊆ (G.source : Set X) := by rintro x ⟨y, hy, rfl⟩; exact y.property
  have hpre : (Subtype.val : G.source → X) ⁻¹' S = L :=
    preimage_image_eq _ Subtype.val_injective
  have hS : CohomologyVanishesNear I (q + 1) S :=
    cohomologyVanishesNear_of_openRestriction I G.source _ hSG (by rw [hpre]; exact hL)
  obtain ⟨Z, hZW, hSZ, hz⟩ := hS W (hSG.trans (G.source_subset.trans hW)) a
  exact ⟨Z, hZW, G.subset_image_preimage_box.trans hSZ, hz⟩

end ChartHullGraph

variable {X : TopCat.{0}} {d : ℕ} {e : X → Fin d → ℂ} {O : X.Sheaf CommRingCat.{0}}
  (C : AnalyticSectionCoordinates O e)

local notation "R" => LocallyFreeRank.toRingSheaf X O

include C in
/-- A coherent module admits a finite generating row near a compact holomorphic hull. -/
theorem hasFiniteGeneratorsNear_coordinateHolomorphicHull
    (M : SheafOfModules.{0} R) [IsCoherent M] {K : Set X} (hK : IsCompact K)
    (hfixed : coordinateHolomorphicHull e K = K) : HasFiniteGeneratorsNear M K := by
  obtain ⟨G⟩ := exists_chartHullGraph C.isOpenEmbedding hK hfixed isOpen_univ (subset_univ K)
  exact G.hasFiniteGeneratorsNear C M

/-- Positive-degree cohomology of a coherent module vanishes after shrinking
around a compact holomorphic hull. -/
theorem cohomologyVanishesNear_coordinateHolomorphicHull
    (M : SheafOfModules.{0} R) [IsCoherent M]
    (I : InjectiveResolution ((analyticModuleToComplexSheaf C).obj M)) {K : Set X}
    (hK : IsCompact K) (hfixed : coordinateHolomorphicHull e K = K) (q : ℕ) :
    CohomologyVanishesNear I (q + 1) K := by
  intro W hW a
  obtain ⟨G⟩ := exists_chartHullGraph C.isOpenEmbedding hK hfixed W.isOpen hW
  exact G.cohomologyClassVanishesNear C M I Subset.rfl a

/-- The preimage of a compact hull in an open containing it is compact. -/
theorem isCompact_preimage_openSubtype {G : Opens X} {K : Set X}
    (hK : IsCompact K) (hKG : K ⊆ (G : Set X)) : IsCompact (Subtype.val ⁻¹' K : Set G) :=
  G.isOpenEmbedding'.isEmbedding.isInducing.isCompact_preimage' hK
    (fun x hx => ⟨⟨x, hKG hx⟩, rfl⟩)

end ArtinComparison

end Langlands.Cohomology
