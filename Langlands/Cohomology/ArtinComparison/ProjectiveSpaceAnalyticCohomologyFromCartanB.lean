import Langlands.Cohomology.ArtinComparison.ComplexAnalyticOpenSectionSurjectivity
import Langlands.Cohomology.ArtinComparison.ComplexChartBallCovers
import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicCechFiniteness
import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicCoverSections
import Langlands.Cohomology.ArtinComparison.ComplexProjectivePointsGeometry
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCohomologyFiniteAllDegrees
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceHolomorphicStructureCoherentProof
import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic

/-! # Cartan–Serre finiteness from chart Cartan's Theorem B -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace
open Langlands.AlgebraicGeometry.PointManifold Langlands.Cohomology.SiteCech
open Stacks.SheafOfModules
open Stacks.SheafOfModules.TensorOver (isCoherent_iff)

noncomputable section

namespace Langlands.Cohomology.ArtinComparison

private theorem openTupleIntersection_eq_iInf {X : TopCat} {k : ℕ} (U : Fin k → Opens X)
    (q : ℕ) (α : Fin (q + 1) → Fin k) :
    openTupleIntersection U q α = ⨅ j, U (α j) :=
  Opens.ext (Opens.coe_iInf (fun j => U (α j))).symm

set_option maxHeartbeats 1000000 in
/-- On a compact smooth complex point space with a coherent structure sheaf, chart
Cartan's Theorem B implies finite-dimensional cohomology in every degree. -/
theorem finite_cohomology_of_cartanB (hB : ComplexChartCartanTheoremBStatement)
    (Y : Over (Spec (.of ℂ))) [Smooth Y.hom] [CompactSpace (complexPoints Y)]
    [T2Space (complexPoints Y)] (F : SheafOfModules.{0} (complexHolomorphicRings Y))
    (hO : IsCoherent (.unit (complexHolomorphicRings Y))) (hF : IsCoherent F) (n : ℕ) :
    Module.Finite ℂ ((complexAnalyticModuleCohomology Y n).obj F : Type) := by
  classical
  let : F.IsFiniteType := hF.isFiniteType
  obtain ⟨I, N, hN, hp⟩ := (isFiniteTypeSections_of_isFiniteType F).exists_generators
  have hNcover (x : complexPoints Y) : ∃ i, x ∈ N i :=
    ((Opens.coversTop_iff _ N).mp hN).exists_mem x
  let p₀ (x : complexPoints Y) : I := (hNcover x).choose
  choose r s hs using hp
  obtain ⟨k, C, p, houter⟩ := exists_nestedComplexChartBallCover
    (fun x => N (p₀ x)) (fun x => (hNcover x).choose_spec)
  let U := C.inner
  let V := C.outer
  have hU (x : complexPoints Y) : ∃ i, x ∈ U i := C.covers x
  have hUV (i : Fin k) : U i ≤ V i :=
    fun _ hx => ⟨hx.1, Metric.ball_subset_ball (C.inner_lt_outer i).le hx.2⟩
  have hV (x : complexPoints Y) : ∃ i, x ∈ V i := by
    obtain ⟨i, hi⟩ := hU x
    exact ⟨i, hUV i hi⟩
  let sV (i : Fin k) (j : Fin (r (p₀ (p i)))) : F.val.obj (op (V i)) :=
    res F (homOfLE (houter i)) (s (p₀ (p i)) j)
  let G := complexHolomorphicSectionFamilyOfCover F V (fun i => r (p₀ (p i))) sV

  have hproj (A : Fin k → Opens (complexPoints Y))
      (q : ℕ) (α : Fin (q + 1) → Fin k) : openTupleIntersection A q α ≤ A (α 0) :=
    fun _ hx => Set.mem_iInter.mp hx 0
  have hsource (A : Fin k → Opens (complexPoints Y)) (hA : ∀ i, A i ≤ V i)
      (q : ℕ) (α : Fin (q + 1) → Fin k) :
      (openTupleIntersection A q α : Set (complexPoints Y)) ⊆
        (complexPointChart (C.chart (α 0))).source :=
    fun _ hx => complexChartBall_subset_source _ _ _ (hA _ (hproj A q α hx))
  have hconvexU (q : ℕ) (α : Fin (q + 1) → Fin k) :
      IsComplexHolomorphicallyConvex (openTupleIntersection U q α) := by
    rw [openTupleIntersection_eq_iInf]
    exact C.isComplexHolomorphicallyConvex_innerInter α
  have hconvexV (q : ℕ) (α : Fin (q + 1) → Fin k) :
      IsComplexHolomorphicallyConvex (openTupleIntersection V q α) := by
    rw [openTupleIntersection_eq_iInf]
    exact C.isComplexHolomorphicallyConvex_outerInter α
  have hzero (A : Fin k → Opens (complexPoints Y)) (hA : ∀ i, A i ≤ V i)
      (hconvex : ∀ q α, IsComplexHolomorphicallyConvex (openTupleIntersection A q α))
      (q : ℕ) (α : Fin (q + 1) → Fin k) :
      ∀ (E : SheafOfModules.{0} (complexHolomorphicRingsOn Y (openTupleIntersection A q α))),
        IsCoherent E → ∀ m : ℕ,
        IsZero ((complexAnalyticModuleOnToComplexSheaf Y (openTupleIntersection A q α) ⋙
          TopologicalDerivedSections.ordinaryCohomology
            (TopCat.of (openTupleIntersection A q α)) ℂ (m + 1)).obj E) :=
    hB Y _ (C.chart (α 0)) _ (hsource A hA q α) (hconvex q α)

  let B := (complexAnalyticModuleToComplexSheaf Y).obj F
  have hacyclic (A : Fin k → Opens (complexPoints Y))
      (hAcover : ∀ x : complexPoints Y, ∃ i, x ∈ A i) (hA : ∀ i, A i ≤ V i)
      (hconvex : ∀ q α, IsComplexHolomorphicallyConvex (openTupleIntersection A q α)) :
      ComplexDerivedComparison.TermAcyclic (finiteOpenCoverCochains A hAcover ℂ) B := by
    apply termAcyclic_of_openIntersections A hAcover ℂ B
    intro q α m
    let W := openTupleIntersection A q α
    let E := (complexAnalyticModuleRestrict Y W).obj F
    have hE : IsCoherent E := complexAnalyticModuleRestrict_isCoherent Y W F hF
    exact (hzero A hA hconvex q α E hE m).of_iso
      ((complexAnalyticModuleOpenCohomologyIso Y W (m + 1)).app F)

  have hsurj (A : Fin k → Opens (complexPoints Y))
      (hAcover : ∀ x : complexPoints Y, ∃ i, x ∈ A i) (hA : ∀ i, A i ≤ V i)
      (hconvex : ∀ q α, IsComplexHolomorphicallyConvex (openTupleIntersection A q α)) :
      G.CechSurjective A hAcover := by
    intro q i
    let α := (Fintype.equivFin (Fin (q + 1) → Fin k)).symm i
    let W := openTupleIntersection A q α
    have hsub : W ≤ V (α 0) := (hproj A q α).trans (hA _)
    change Function.Surjective (complexHolomorphicSectionLinearCombination F (G.sections W))
    apply surjective_complexHolomorphicSectionFamilyOfCover F V _ sV (α 0) hsub
    let t : Fin (r (p₀ (p (α 0)))) → F.val.obj (op W) :=
      fun i => res F (homOfLE hsub) (sV (α 0) i)
    have hπ : Epi (freeToOver F t) := by
      simpa only [t, sV, res_res, homOfLE_comp] using
        (epi_freeToOver_of_generatesLocally F (hsub.trans (houter (α 0))) _ (hs (p₀ (p (α 0)))))
    exact complexAnalyticOpenSectionSurjectivity Y W F _ t hO hF hπ
      (fun E hE => hzero A hA hconvex q α E hE 0)

  let PU := finiteOpenCoverCechPresentation U hU
  let PV := finiteOpenCoverCechPresentation V hV
  let tuple (q : ℕ) (i : Fin (PU.size q)) : Fin (q + 1) → Fin k :=
    (Fintype.equivFin (Fin (q + 1) → Fin k)).symm i
  have hcompact (q : ℕ) (i : Fin (PU.size q)) :
      IsCompact (closure (PU.index q i : Set (complexPoints Y))) ∧
        closure (PU.index q i : Set (complexPoints Y)) ⊆ (PV.index q i : Set (complexPoints Y)) := by
    change IsCompact (closure (openTupleIntersection U q (tuple q i) : Set (complexPoints Y))) ∧
      closure (openTupleIntersection U q (tuple q i) : Set (complexPoints Y)) ⊆
        (openTupleIntersection V q (tuple q i) : Set (complexPoints Y))
    rw [openTupleIntersection_eq_iInf, openTupleIntersection_eq_iInf]
    exact C.closure_innerInter (tuple q i)
  exact G.finite_cohomology_of_nested_covers U V hU hV hUV
    (hsurj U hU hUV hconvexU) (hsurj V hV (fun _ => le_rfl) hconvexV)
    (hacyclic V hV (fun _ => le_rfl) hconvexV) (hacyclic U hU hUV hconvexU)
    (fun q i => C.chart (tuple q i 0))
    (fun q i => hsource V (fun _ => le_rfl) q (tuple q i))
    (fun q i => (hcompact q i).1) (fun q i => (hcompact q i).2) n

/-- The projective finiteness statement follows from chart Cartan's Theorem B. -/
theorem projectiveSpaceAnalyticCohomologyFiniteAllDegrees_of_cartanB
    (hB : ComplexChartCartanTheoremBStatement) :
    ProjectiveSpaceAnalyticCohomologyFiniteAllDegreesStatement := by
  intro n q F hF
  obtain ⟨hs, hc, hT2⟩ := complexProjectivePointsGeometry n
  let : SmoothOfRelativeDimension n (complexProjectiveSpace n complexBasePoint).hom := hs
  let : Smooth (complexProjectiveSpace n complexBasePoint).hom :=
    SmoothOfRelativeDimension.smooth (n := n) _
  let : CompactSpace (complexPoints (complexProjectiveSpace n complexBasePoint)) := hc
  let : T2Space (complexPoints (complexProjectiveSpace n complexBasePoint)) := hT2
  exact finite_cohomology_of_cartanB hB _ F
    ((isCoherent_iff _).1 (projectiveSpaceHolomorphicStructureCoherent n))
    ((isCoherent_iff F).1 hF) q

end Langlands.Cohomology.ArtinComparison
