import Langlands.Cohomology.ArtinComparison.ComplexChartHullCohomology
import Langlands.Analysis.SeveralComplex.PolydiscPolynomialApproximation
import Mathlib.Analysis.Analytic.Polynomial

/-! # Scalar approximation near compact holomorphic hulls -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Filter Opposite Set TopologicalSpace Topology
open Langlands.Cohomology.OpenMayerVietoris
open Langlands.Analysis.SeveralComplex
open Langlands.Analysis.ConvergentPowerSeries (polydisc)
open Stacks.SheafOfModules

namespace Langlands.Cohomology

namespace AnalyticGraph

variable {X Y : TopCat.{0}} {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]
  {e : X → ι → ℂ} {d : Y → η → ℂ} {O : X.Sheaf CommRingCat.{0}}
  {A : Y.Sheaf CommRingCat.{0}} (G : AnalyticGraph (κ := κ) e d)
  (C : AnalyticSectionCoordinates O e) (D : AnalyticSectionCoordinates A d)

local notation "R" => LocallyFreeRank.toRingSheaf X O
local notation "S" => LocallyFreeRank.toRingSheaf Y A
local notation "P" => G.modulePushforward C D (SheafOfModules.unit R)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of scalar functions to the graph, as a map of ambient modules. -/
def unitRestriction : SheafOfModules.unit.{0} S ⟶ P where
  val :=
    { app U := ModuleCat.ofHom (X := (SheafOfModules.unit.{0} S).val.obj U) (Y := (P).val.obj U)
        { toFun := G.restrictSection C D U.unop
          map_add' := map_add _
          map_smul' z s := by
            change G.restrictSection C D U.unop
              ((show A.obj.obj U from z) * (show A.obj.obj U from s)) = _
            exact map_mul _ _ _ }
      naturality h := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        exact G.restrictSection_res C D h.unop s }

set_option backward.isDefEq.respectTransparency false in
/-- Scalar functions on a closed analytic graph lift locally to the ambient polydisc. -/
theorem epi_unitRestriction (hG : IsClosed (range G.map)) :
    Epi (G.unitRestriction C D) := by
  apply EpiMono.epi_of_isLocallySurjective
  change TopCat.Presheaf.IsLocallySurjective _
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U s y hy
  change O.obj.obj (op (G.preimage U)) at s
  by_cases hyG : y ∈ range G.map
  · obtain ⟨x, rfl⟩ := hyG
    let W := G.liftOpen C D (U := U) (G.preimage U)
    have hp : G.preimage W = G.preimage U := G.preimage_liftOpen C D le_rfl
    refine ⟨W, inf_le_left, ⟨G.extendTo C D inf_le_right s, ?_⟩, ?_⟩
    · change G.restrictSection C D W (G.extendTo C D inf_le_right s) =
        resR R ((Opens.map G.map).map (homOfLE inf_le_left : W ⟶ U)) s
      exact G.restrictSection_extendTo C D inf_le_right hp.le s
    · exact ⟨hy, x, hy, (G.base_apply_map x).symm⟩
  · let W := U ⊓ (⟨(range G.map)ᶜ, hG.isOpen_compl⟩ : Opens Y)
    have hW : G.preimage W = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      exact (hx.2 (mem_range_self x)).elim
    have h : Subsingleton ((SheafOfModules.unit.{0} R).val.obj (op (G.preimage W))) :=
      AddCommGrpCat.subsingleton_of_isZero
        (TopCat.Sheaf.isTerminalOfEqEmpty
          ((SheafOfModules.toSheaf R).obj (SheafOfModules.unit.{0} R)) hW).isZero
    exact ⟨W, inf_le_left, ⟨0, h.elim _ _⟩, ⟨hy, hyG⟩⟩

end AnalyticGraph

namespace ArtinComparison

variable {X : TopCat.{0}} {d : ℕ} {e : X → Fin d → ℂ} {O : X.Sheaf CommRingCat.{0}}
  (C : AnalyticSectionCoordinates O e)

local notation "Rings" => LocallyFreeRank.toRingSheaf X O

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem ChartHullGraph.exists_analytic_extension_near_box {K : Set X} {W : Opens X}
    (G : ChartHullGraph e K (W : Set X)) (s : O.obj.obj (op W)) :
    ∃ f : (Fin (d + G.dim) → ℂ) → ℂ, AnalyticOnNhd ℂ f (polydisc G.outerRadius) ∧
      ∀ x : W, x.val ∈ K → f (G.globalCoordinates (e x)) = C.eval W s x := by
  let C₀ := C.restrict G.source
  let D := G.ambientCoords
  let P := G.graph.modulePushforward C₀ D (SheafOfModules.unit.{0}
    (LocallyFreeRank.toRingSheaf (TopCat.of G.source) (G.source.sheafRestrict.obj O)))
  let π := G.graph.unitRestriction C₀ D
  have : Epi π := G.graph.epi_unitRestriction C₀ D G.isClosed_range
  have : IsCoherent (SheafOfModules.unit.{0} G.ambientRings) := G.isCoherent_ambientUnit
  have : IsCoherent P :=
    @AnalyticGraph.isCoherent_modulePushforward _ _ _ _ _ _ _ _ _ _ _ _
      G.graph C₀ D G.isClosed_range _ (isCoherent_structure_of_analyticSectionCoordinates C₀)
  have : IsCoherent (kernel π) := isCoherent_kernel π
  let F := analyticModuleToComplexSheaf D
  have : F.Additive := analyticModuleToComplexSheaf_additive D
  have : F.PreservesHomology := analyticModuleToComplexSheaf_preservesHomology D
  have : PreservesFiniteLimits F := Functor.preservesFiniteLimits_of_preservesHomology F
  have : PreservesFiniteColimits F := Functor.preservesFiniteColimits_of_preservesHomology F
  let I := injectiveResolution (F.obj (kernel π))
  have hbox := (G.finiteGeneratorsNear_and_cohomologyVanishesNear_box (kernel π) I).2 0
  let S := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel π)
    (inferInstanceAs (Mono (kernel.ι π))) (inferInstanceAs (Epi π))
  have hS' := hS.map_of_exact F
  let U₀ := G.graph.preimage ⊤
  let j : G.source.isOpenEmbedding.functor.obj U₀ ⟶ W :=
    homOfLE (by rintro _ ⟨x, _, rfl⟩; exact G.source_subset x.property)
  let s₀ : (F.obj S.X₃).obj.obj (op ⊤) := O.obj.map j.op s
  obtain ⟨B, hB, hboxB, b, hb⟩ := exists_section_lift_of_vanishesNear
    hS' I hbox (U := ⊤) (subset_univ G.box) s₀
  obtain ⟨f, hf, he⟩ := D.exists_analytic (U := B) b
  refine ⟨f, hf.mono (G.outer_subset_image_box.trans (image_mono hboxB)), ?_⟩
  intro x hx
  let y : G.source := ⟨x.val, G.subset_source hx⟩
  have hyB : G.graph.map y ∈ B := hboxB (G.map_mem_box hx)
  have hpre : G.graph.preimage B ≤ U₀ := fun _ hz => hB hz
  have hb' : G.graph.restrictSection C₀ D B b =
      (G.source.sheafRestrict.obj O).obj.map (homOfLE hpre).op (O.obj.map j.op s) := hb
  have hres := congrArg (fun t => C₀.eval (G.graph.preimage B) t ⟨y, hyB⟩) hb'
  rw [G.graph.eval_restrictSection C₀ D, C₀.eval_res] at hres
  rw [show e x.val = e y.val from rfl, G.globalCoordinates_apply y]
  calc
    _ = D.eval B b ⟨G.graph.map y, hyB⟩ := he ⟨G.graph.map y, hyB⟩
    _ = C₀.eval U₀ (O.obj.map j.op s) ⟨y, trivial⟩ := hres
    _ = C.eval W s x := C.eval_res j.le s ⟨x.val, ⟨y, trivial, rfl⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- A scalar section on a neighborhood of a compact holomorphic hull is uniformly
approximable there by scalar sections on the entire coordinate open. -/
theorem exists_global_scalar_approximation {K : Set X} {W : Opens X} (hK : IsCompact K)
    (hfixed : coordinateHolomorphicHull e K = K) (hKW : K ⊆ (W : Set X))
    (s : O.obj.obj (op W)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : O.obj.obj (op (⊤ : Opens X)), ∀ x : W, x.val ∈ K →
      ‖C.eval W s x - C.eval ⊤ t ⟨x.val, trivial⟩‖ < ε := by
  obtain ⟨G⟩ := exists_chartHullGraph C.isOpenEmbedding hK hfixed W.isOpen hKW
  obtain ⟨f, hf, hs⟩ := G.exists_analytic_extension_near_box C s
  obtain ⟨P, hP⟩ := exists_polynomials_tendstoUniformlyOn_polydisc G.innerRadius_lt_outerRadius hf
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hP ε hε).exists
  have hp : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (G.globalCoordinates z) (P n))
      (e '' (⊤ : Opens X)) := by
    apply (AnalyticOnNhd.eval_mvPolynomial (P n)).comp
      (G.analyticOnNhd_globalCoordinates.mono (image_subset_range _ _))
    exact mapsTo_univ _ _
  obtain ⟨t, ht⟩ := C.exists_section hp
  refine ⟨t, fun x hx => ?_⟩
  rw [ht, ← hs x hx, ← dist_eq_norm]
  exact hn _ (G.globalCoordinates_mem_inner hx)

include C in
set_option backward.isDefEq.respectTransparency false in
/-- On a neighborhood of a compact holomorphic hull, a section lifts to
coefficients for any finite generating row defined there. -/
theorem exists_freeToOver_coefficients_near_hull
    (M : SheafOfModules.{0} Rings) [IsCoherent M] {G W : Opens X} (hWG : W ≤ G)
    {m : Type} [Fintype m] (u : m → ToType (M.val.obj (op G)))
    [Epi (freeToOver M u)] {K : Set X} (hK : IsCompact K)
    (hfixed : coordinateHolomorphicHull e K = K) (hKW : K ⊆ (W : Set X))
    (s : ToType (M.val.obj (op W))) :
    ∃ (V : Opens X) (hVW : V ≤ W), K ⊆ (V : Set X) ∧
      ∃ c : m → ToType ((Rings).obj.obj (op V)),
        res M (homOfLE hVW) s = ∑ j, c j • res M (homOfLE (hVW.trans hWG)) (u j) := by
  have : IsCoherent (SheafOfModules.unit.{0} Rings) :=
    isCoherent_structure_of_analyticSectionCoordinates C
  let N := (G.sheafOfModulesEquivOver Rings).functor.obj (kernel (freeToOver M u))
  have : IsCoherent N := isCoherent_open_free_kernel Rings M G (freeToOver M u)
  let I := injectiveResolution ((analyticSliceModuleToComplexSheaf C G).obj (kernel (freeToOver M u)))
  have hKG := hKW.trans hWG
  have hvan := cohomologyVanishesNear_coordinateHolomorphicHull (C.restrict G) N
    (show InjectiveResolution ((analyticModuleToComplexSheaf (C.restrict G)).obj N) from I)
    (isCompact_preimage_openSubtype hK hKG)
    (coordinateHolomorphicHull_preimage_fixed e (Subtype.val : G → X) hfixed) 0
  exact exists_freeToOver_coefficients_of_vanishesNear C M hWG u hKW I hvan s

end ArtinComparison

end Langlands.Cohomology
