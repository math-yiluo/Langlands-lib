import Langlands.Cohomology.ArtinComparison.ComplexChartCoordinates
import Langlands.Cohomology.AnalyticGraphRestriction
import Langlands.Analysis.SeveralComplex.ComplexBoxCoordinates
import Langlands.Analysis.ConvergentPowerSeries.Eval
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! # Closed analytic graphs of compact holomorphic hulls -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set TopologicalSpace Topology
open scoped NNReal
open Langlands.AlgebraicGeometry.PointManifold
open Langlands.Analysis.SeveralComplex
open Langlands.Analysis.ConvergentPowerSeries (polydisc)

namespace Langlands.Cohomology.ArtinComparison

/-- The open polydisc in the affine analytic model. -/
def affineOpenPolydisc {n : ℕ} (r : Fin n → ℝ≥0) : Opens (AnalyticSpace.Kn ℂ n) where
  carrier := {x | ∀ i, ‖AnalyticSpace.knCoord ℂ n x i‖ < (r i : ℝ)}
  is_open' := by
    rw [show {x | ∀ i, ‖AnalyticSpace.knCoord ℂ n x i‖ < (r i : ℝ)} =
      ⋂ i, {x | ‖AnalyticSpace.knCoord ℂ n x i‖ < (r i : ℝ)} from Set.ext fun x => by simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      ((continuous_apply i).comp (AnalyticSpace.knCoord ℂ n).continuous).norm continuous_const

/-- Coordinates on the open polydisc. -/
abbrev affinePolydiscCoordinates {n : ℕ} (r : Fin n → ℝ≥0) (x : affineOpenPolydisc r) :
    Fin n → ℂ :=
  AnalyticSpace.knCoord ℂ n x.val

private theorem mem_range_affinePolydiscCoordinates {n : ℕ} {r : Fin n → ℝ≥0}
    {z : Fin n → ℂ} :
    z ∈ range (affinePolydiscCoordinates r) ↔ ∀ i, ‖z i‖ < (r i : ℝ) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact x.property
  · intro hz
    let k := AnalyticSpace.knCoord ℂ n
    exact ⟨⟨k.symm z, by change ∀ i, ‖k (k.symm z) i‖ < _; simpa only [k.apply_symm_apply]⟩,
      k.apply_symm_apply z⟩

private def productCoordinates (d m : ℕ) :
    (Fin (d + m) → ℂ) ≃L[ℂ] ((Fin d → ℂ) × (Fin m → ℂ)) :=
  (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : Fin (d + m) => ℂ)
    finSumFinEquiv).symm.trans (ContinuousLinearEquiv.sumPiEquivProdPi ℂ _ _ (fun _ => ℂ))

private theorem productCoordinates_symm_apply {d m : ℕ}
    (z : Fin d → ℂ) (w : Fin m → ℂ) (i : Fin d ⊕ Fin m) :
    (productCoordinates d m).symm (z, w) (finSumFinEquiv i) = Sum.elim z w i := by
  have h := (productCoordinates d m).apply_symm_apply (z, w)
  cases i with
  | inl i => exact congrFun (congrArg Prod.fst h) i
  | inr i => exact congrFun (congrArg Prod.snd h) i

section Hull

variable {X X' : Type} {d : ℕ} (e : X → Fin d → ℂ)

/-- Holomorphic hull in the coordinate open of `e`, expressed on its domain. -/
abbrev coordinateHolomorphicHull : ClosureOperator (Set X) :=
  functionNormHull (fun f : {f : (Fin d → ℂ) → ℂ // AnalyticOnNhd ℂ f (range e)} => f.val ∘ e)

/-- Pulling a fixed hull back to a smaller coordinate open preserves the hull condition. -/
theorem coordinateHolomorphicHull_preimage_fixed
    (j : X' → X) {K : Set X} (hK : coordinateHolomorphicHull e K = K) :
    coordinateHolomorphicHull (e ∘ j) (j ⁻¹' K) = j ⁻¹' K := by
  apply Subset.antisymm _ ((coordinateHolomorphicHull (e ∘ j)).le_closure _)
  intro x hx
  change j x ∈ K
  rw [← hK]
  intro f b hb
  let g : {f : (Fin d → ℂ) → ℂ // AnalyticOnNhd ℂ f (range (e ∘ j))} :=
    ⟨f.val, f.property.mono (by rintro _ ⟨y, rfl⟩; exact ⟨j y, rfl⟩)⟩
  exact hx g b (fun y hy => hb (j y) hy)

/-- Every fixed holomorphic hull in the chart is fixed by the coordinate hull. -/
theorem coordinateHolomorphicHull_fixed_of_complexHolomorphicHull
    {Y : Over (Spec (.of ℂ))} (c : PointChart Y d) {U : Opens (complexPoints Y)}
    (hU : (U : Set (complexPoints Y)) ⊆ (complexPointChart c).source) {K : Set U}
    (hK : complexHolomorphicHull U K = K) :
    coordinateHolomorphicHull (fun x : U => complexPointChart c x.val) K = K := by
  apply Subset.antisymm _ ((coordinateHolomorphicHull _).le_closure _)
  intro x hx
  rw [← hK]
  intro f b hb
  let g : {f : (Fin d → ℂ) → ℂ //
      AnalyticOnNhd ℂ f (range (fun y : U => complexPointChart c y.val))} :=
    ⟨chartSection c f, (analyticOnNhd_chartSection c hU f).mono
      (by rintro _ ⟨y, rfl⟩; exact ⟨y.val, y.property, rfl⟩)⟩
  have hg (y : U) : g.val (complexPointChart c y.val) = f.val y := by
    change chartSection c f (complexPointChart c y.val) = _
    rw [chartSection, (complexPointChart c).left_inv (hU y.property), dite_eq_left y.property]
  rw [← hg x]
  exact hx g b (fun y hy => by
    change ‖g.val (complexPointChart c y.val)‖ ≤ b
    rw [hg]
    exact hb y hy)

end Hull

variable {X : TopCat.{0}} {d : ℕ} (e : X → Fin d → ℂ)

/-- A compact hull in a chart sits on a closed analytic graph in an affine polydisc.
The source can be confined to a prescribed neighborhood of the compact. The graph
coordinates are analytic throughout the chart, including beyond the graph's source. -/
structure ChartHullGraph (K V : Set X) where
  dim : ℕ
  radius : Fin (d + dim) → ℝ≥0
  radius_pos : ∀ i, 0 < radius i
  source : Opens X
  subset_source : K ⊆ source
  source_subset : (source : Set X) ⊆ V
  graph : AnalyticGraph (X := TopCat.of source) (Y := TopCat.of (affineOpenPolydisc radius))
    (κ := Fin dim) (fun x : source => e x.val)
    (affinePolydiscCoordinates radius)
  analyticOnNhd_functions : AnalyticOnNhd ℂ graph.functions (range e)
  isClosed_range : IsClosed (range graph.map)
  norm_graph_lt : ∀ x ∈ K, ∀ i,
    ‖graph.coordinates.symm (e x, graph.functions (e x)) i‖ <
      (radius i : ℝ) / 4

namespace ChartHullGraph

variable {e} {K V : Set X} (G : ChartHullGraph e K V)

/-- The graph in affine coordinates, defined analytically on the whole coordinate open. -/
def globalCoordinates (z : Fin d → ℂ) : Fin (d + G.dim) → ℂ :=
  G.graph.coordinates.symm (z, G.graph.functions z)

theorem analyticOnNhd_globalCoordinates : AnalyticOnNhd ℂ G.globalCoordinates (range e) := by
  intro z hz
  exact (G.graph.coordinates.symm.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_id.prod (G.analyticOnNhd_functions z hz))

theorem globalCoordinates_apply (x : G.source) :
    G.globalCoordinates (e x.val) =
      affinePolydiscCoordinates G.radius (G.graph.map x) := by
  rw [globalCoordinates, ← G.graph.coordinates_apply, G.graph.coordinates.symm_apply_apply]

/-- The smaller polydisc for uniform approximation. -/
def innerRadius (i : Fin (d + G.dim)) : ℝ≥0 := G.radius i / 4

/-- The polydisc on which analyticity of the approximated functions is required. -/
def outerRadius (i : Fin (d + G.dim)) : ℝ≥0 := G.radius i / 3

theorem innerRadius_lt_outerRadius (i : Fin (d + G.dim)) :
    G.innerRadius i < G.outerRadius i := by
  have h : 0 < (G.radius i : ℝ) := by exact_mod_cast G.radius_pos i
  have h' : (G.radius i : ℝ) / 4 < (G.radius i : ℝ) / 3 := by linarith
  exact_mod_cast h'

theorem globalCoordinates_mem_inner {x : X} (hx : x ∈ K) :
    G.globalCoordinates (e x) ∈ polydisc G.innerRadius := by
  intro i
  exact_mod_cast (G.norm_graph_lt x hx i).le

/-- The positive endpoints of the real box in the ambient polydisc. -/
def boxBound : (Fin (d + G.dim) ⊕ Fin (d + G.dim)) → ℝ :=
  Sum.elim (fun i => (G.outerRadius i : ℝ)) fun i => (G.outerRadius i : ℝ)

theorem neg_boxBound_le : -G.boxBound ≤ G.boxBound := by
  intro i
  have h : 0 ≤ G.boxBound i := by
    cases i <;> exact NNReal.coe_nonneg _
  change -G.boxBound i ≤ G.boxBound i
  linarith

/-- The compact real box in the open polydisc. -/
def box : Set (affineOpenPolydisc G.radius) :=
  ((complexRealCoordinates _) ∘ affinePolydiscCoordinates G.radius) ⁻¹'
    Icc (-G.boxBound) G.boxBound

theorem box_subset_range :
    Icc (-G.boxBound) G.boxBound ⊆
      range ((complexRealCoordinates _) ∘ affinePolydiscCoordinates G.radius) := by
  intro z hz
  let e := complexRealCoordinates (Fin (d + G.dim))
  have hab (i : Fin (d + G.dim)) :
      |(e.symm z i).re| ≤ (G.outerRadius i : ℝ) ∧
      |(e.symm z i).im| ≤ (G.outerRadius i : ℝ) := by
    have he := e.apply_symm_apply z
    constructor
    · rw [← complexRealCoordinates_inl, show complexRealCoordinates _ = e from rfl, he]
      exact abs_le.mpr ⟨hz.1 (.inl i), hz.2 (.inl i)⟩
    · rw [← complexRealCoordinates_inr, show complexRealCoordinates _ = e from rfl, he]
      exact abs_le.mpr ⟨hz.1 (.inr i), hz.2 (.inr i)⟩
  obtain ⟨x, hx⟩ := (mem_range_affinePolydiscCoordinates (r := G.radius)
    (z := e.symm z)).mpr fun i => by
      have h := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hab i).1 (hab i).2)
      have hp : 0 < (G.radius i : ℝ) := by exact_mod_cast G.radius_pos i
      have heq : (G.outerRadius i : ℝ) = (G.radius i : ℝ) / 3 := rfl
      linarith
  exact ⟨x, (congrArg e hx).trans (e.apply_symm_apply z)⟩

theorem outer_subset_image_box :
    polydisc G.outerRadius ⊆ affinePolydiscCoordinates G.radius '' G.box := by
  intro z hz
  let e := complexRealCoordinates (Fin (d + G.dim))
  have h (i : Fin (d + G.dim)) : ‖z i‖ ≤ (G.outerRadius i : ℝ) := by
    exact_mod_cast hz i
  have hzbox : e z ∈ Icc (-G.boxBound) G.boxBound := by
    have hre (i : Fin (d + G.dim)) : |(z i).re| ≤ (G.outerRadius i : ℝ) :=
      (Complex.abs_re_le_norm _).trans (h i)
    have him (i : Fin (d + G.dim)) : |(z i).im| ≤ (G.outerRadius i : ℝ) :=
      (Complex.abs_im_le_norm _).trans (h i)
    exact ⟨fun i => by cases i with
        | inl i => exact (abs_le.mp (hre i)).1
        | inr i => exact (abs_le.mp (him i)).1,
      fun i => by cases i with
        | inl i => exact (abs_le.mp (hre i)).2
        | inr i => exact (abs_le.mp (him i)).2⟩
  obtain ⟨x, hx⟩ := G.box_subset_range hzbox
  rw [← hx] at hzbox
  exact ⟨x, hzbox, e.injective hx⟩

theorem map_mem_box {x : G.source} (hx : x.val ∈ K) : G.graph.map x ∈ G.box := by
  have h : G.globalCoordinates (e x.val) ∈ polydisc G.outerRadius :=
    fun i => (G.globalCoordinates_mem_inner hx i).trans (G.innerRadius_lt_outerRadius i).le
  rw [G.globalCoordinates_apply] at h
  obtain ⟨y, hy, he⟩ := G.outer_subset_image_box h
  exact (Subtype.ext ((AnalyticSpace.knCoord ℂ _).injective he) : y = G.graph.map x) ▸ hy

end ChartHullGraph

private theorem exists_small_normalized_power {K : Set X} (hK : IsCompact K)
    {f : X → ℂ} (hfc : Continuous f) {r : ℝ} (hr : 0 < r)
    (hf : ∀ x ∈ K, ‖f x‖ < r) :
    ∃ p : ℕ, ∀ x ∈ K, ‖(f x / (r : ℂ)) ^ p‖ < 1 / 4 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, fun _ hx => False.elim hx⟩
  have hn : Continuous (fun x : X => ‖f x / (r : ℂ)‖) := (hfc.div_const _).norm
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne hn.continuousOn
  have hy' : ‖f y / (r : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_iff₀ hr, one_mul]
    exact hf y hy
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 4 by norm_num) hy'
  exact ⟨p, fun x hx => by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hmax hx) _).trans_lt hp⟩

/-- Rescaled powers of finitely many holomorphic separators give a closed graph in a
polydisc, with the compact hull in its smaller concentric polydisc. -/
theorem exists_chartHullGraph {e : X → Fin d → ℂ} (he : IsOpenEmbedding e)
    {K V : Set X} (hK : IsCompact K) (hfixed : coordinateHolomorphicHull e K = K)
    (hV : IsOpen V) (hKV : K ⊆ V) : Nonempty (ChartHullGraph e K V) := by
  classical
  let _ : LocallyCompactSpace (range e) := he.isOpen_range.locallyCompactSpace
  let _ : LocallyCompactSpace X := he.isEmbedding.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let _ : T2Space X := he.isEmbedding.t2Space
  let f (g : {f : (Fin d → ℂ) → ℂ // AnalyticOnNhd ℂ f (range e)}) := g.val ∘ e
  have hf (g : {f : (Fin d → ℂ) → ℂ // AnalyticOnNhd ℂ f (range e)}) : Continuous (f g) :=
    g.property.continuousOn.comp_continuous he.continuous (fun x => mem_range_self x)
  obtain ⟨C, s, hKW, hinner, hCV, hC, hpos⟩ :=
    exists_finite_norm_bounds f hf hK hfixed hV hKV
  let m := Fintype.card s
  let a := (Fintype.equivFin s).symm
  choose p hsmall using fun j : Fin m =>
    exists_small_normalized_power hK (hf (a j).val.1) (hpos (a j).1 (a j).2)
      (fun x hx => (hKW hx).2 (a j).1 (a j).2)
  let Q : (Fin d → ℂ) → Fin m → ℂ :=
    fun z j => ((a j).val.1.val z / ((a j).val.2 : ℂ)) ^ p j
  have hQ : AnalyticOnNhd ℂ Q (range e) := by
    intro z hz
    apply AnalyticAt.pi
    intro j
    have h := (a j).val.1.property z hz
    exact (h.div_const (c := ((a j).val.2 : ℂ))).pow _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn he.continuous.continuousOn
  let R : ℝ≥0 := ⟨4 * (max 0 M + 1), by positivity⟩
  let r : Fin (d + m) → ℝ≥0 :=
    fun i => Sum.elim (fun _ => R) (fun _ => 1) (finSumFinEquiv.symm i)
  have hr (i : Fin (d + m)) : 0 < r i := by
    change 0 < Sum.elim _ _ (finSumFinEquiv.symm i)
    cases finSumFinEquiv.symm i
    · change 0 < (4 * (max 0 M + 1) : ℝ)
      linarith [le_max_left (0 : ℝ) M]
    · exact zero_lt_one
  let L := productCoordinates d m
  let H : X → Fin (d + m) → ℂ := fun x => L.symm (e x, Q (e x))
  have hH : Continuous H :=
    L.symm.continuous.comp (he.continuous.prodMk
      (hQ.continuousOn.comp_continuous he.continuous (fun x => mem_range_self x)))
  have hcoord (x : X) (i : Fin d ⊕ Fin m) :
      H x (finSumFinEquiv i) = Sum.elim (e x) (Q (e x)) i :=
    productCoordinates_symm_apply _ _ _
  have hsmall' (x : X) (hx : x ∈ K) (i : Fin (d + m)) :
      ‖H x i‖ < (r i : ℝ) / 4 := by
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    rw [hcoord]
    simp only [r, Equiv.symm_apply_apply]
    cases j with
    | inl j =>
      change ‖e x j‖ < 4 * (max 0 M + 1) / 4
      have h := (norm_le_pi_norm (f := e x) j).trans (hM x hx)
      linarith [le_max_right 0 M]
    | inr j =>
      change ‖Q (e x) j‖ < 1 / 4
      exact hsmall j x hx
  let k := AnalyticSpace.knCoord ℂ (d + m)
  let B := affineOpenPolydisc r
  let W : Opens X := ⟨interior C ∩ (k.symm ∘ H) ⁻¹' (B : Set (AnalyticSpace.Kn ℂ (d + m))),
    isOpen_interior.inter (B.isOpen.preimage (k.symm.continuous.comp hH))⟩
  have hKW' : K ⊆ W := by
    intro x hx
    refine ⟨(hKW hx).1, ?_⟩
    intro i
    change ‖k (k.symm (H x)) i‖ < (r i : ℝ)
    rw [k.apply_symm_apply]
    have h : 0 < (r i : ℝ) := by exact_mod_cast hr i
    linarith [hsmall' x hx i]
  let g : TopCat.of W ⟶ TopCat.of B := TopCat.ofHom ⟨fun x => ⟨k.symm (H x.val), x.2.2⟩,
    (k.symm.continuous.comp (hH.comp continuous_subtype_val)).subtype_mk _⟩
  let G : AnalyticGraph (κ := Fin m) (fun x : W => e x.val) (affinePolydiscCoordinates r) :=
    ⟨g, L, Q, fun x => hQ _ ⟨x.val, rfl⟩, fun x => by
      change L (k (k.symm (H x.val))) = _
      rw [k.apply_symm_apply]
      exact L.apply_symm_apply _⟩
  have hclosed : IsClosed (range g) := by
    have he : range g = Subtype.val ⁻¹' ((k.symm ∘ H) '' C) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.val, interior_subset x.2.1, rfl⟩
      · rintro ⟨x, hx, hxy⟩
        have hxB : k.symm (H x) ∈ B := by
          change k.symm (H x) = y.val at hxy
          rw [hxy]
          exact y.property
        have hsep (t) (ht : t ∈ s) : ‖f t.1 x‖ ≤ t.2 := by
          obtain ⟨j, hj⟩ := a.surjective (⟨t, ht⟩ : s)
          have h := hxB (finSumFinEquiv (Sum.inr j))
          change ‖k (k.symm (H x)) (finSumFinEquiv (Sum.inr j))‖ <
            (r (finSumFinEquiv (Sum.inr j)) : ℝ) at h
          rw [k.apply_symm_apply, hcoord] at h
          change ‖Q (e x) j‖ < (r (finSumFinEquiv (Sum.inr j)) : ℝ) at h
          simp only [r, Equiv.symm_apply_apply, Sum.elim_inr, NNReal.coe_one] at h
          change ‖(f (a j).val.1 x / ((a j).val.2 : ℂ)) ^ p j‖ < 1 at h
          rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (hpos (a j).val (a j).property)] at h
          have hle : ‖f (a j).val.1 x‖ / (a j).val.2 ≤ 1 :=
            le_of_not_gt fun hgt => (one_le_pow₀ hgt.le).not_gt h
          rw [hj] at hle
          exact (div_le_iff₀ (hpos t ht)).mp hle |>.trans_eq (one_mul _)
        exact ⟨⟨x, hinner ⟨hx, hsep⟩, hxB⟩, Subtype.ext hxy⟩
    rw [he]
    exact (hC.image (k.symm.continuous.comp hH)).isClosed.preimage continuous_subtype_val
  exact ⟨⟨m, r, hr, W, hKW', fun _ hx => hCV (interior_subset hx.1),
    G, hQ, hclosed, hsmall'⟩⟩

end Langlands.Cohomology.ArtinComparison
