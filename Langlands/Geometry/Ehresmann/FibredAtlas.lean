import Langlands.Geometry.Ehresmann.ChartFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Fibred atlases and lifts of constant vector fields -/

noncomputable section

open Set Metric Topology Filter Function
open scoped NNReal

namespace Langlands.Geometry.Ehresmann

section ChartBump

variable {M : Type*} [TopologicalSpace M] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The function on `M` equal to `g ∘ φ` on the source of the chart `φ` and to `0` elsewhere. -/
def chartBump (φ : OpenPartialHomeomorph M H) (g : H → ℝ) : M → ℝ :=
  φ.source.indicator (g ∘ φ)

variable {φ ψ : OpenPartialHomeomorph M H} {g : H → ℝ}

omit [NormedSpace ℝ H] in
theorem chartBump_of_mem {x : M} (hx : x ∈ φ.source) : chartBump φ g x = g (φ x) :=
  indicator_of_mem hx _

omit [NormedSpace ℝ H] in
theorem chartBump_of_notMem {x : M} (hx : x ∉ φ.source) : chartBump φ g x = 0 :=
  indicator_of_notMem hx _

omit [NormedSpace ℝ H] in
theorem mem_source_of_chartBump_ne_zero {x : M} (hx : chartBump φ g x ≠ 0) : x ∈ φ.source := by
  by_contra h
  exact hx (chartBump_of_notMem h)

omit [NormedSpace ℝ H] in
theorem chartBump_nonneg (hg : ∀ z, 0 ≤ g z) (x : M) : 0 ≤ chartBump φ g x :=
  indicator_nonneg (fun y _ ↦ hg (φ y)) x

omit [NormedSpace ℝ H] in
theorem chartBump_eq_zero_of_notMem {x : M} (hx : x ∉ φ.symm '' tsupport g) :
    chartBump φ g x = 0 := by
  by_contra h
  apply hx
  have hs := mem_source_of_chartBump_ne_zero h
  rw [chartBump_of_mem hs] at h
  exact ⟨φ x, subset_tsupport g h, φ.left_inv hs⟩

omit [NormedSpace ℝ H] in
theorem image_tsupport_subset_source (hgt : tsupport g ⊆ φ.target) :
    φ.symm '' tsupport g ⊆ φ.source := by
  rintro _ ⟨z, hz, rfl⟩
  exact φ.map_target (hgt hz)

variable [T2Space M]

omit [NormedSpace ℝ H] in
theorem isClosed_image_tsupport (hg : HasCompactSupport g) (hgt : tsupport g ⊆ φ.target) :
    IsClosed (φ.symm '' tsupport g) :=
  (IsCompact.image_of_continuousOn hg (φ.continuousOn_symm.mono hgt)).isClosed

theorem chartBump_eventuallyEq_zero (hg : HasCompactSupport g) (hgt : tsupport g ⊆ φ.target)
    {x : M} (hx : x ∉ φ.symm '' tsupport g) : chartBump φ g =ᶠ[𝓝 x] 0 := by
  filter_upwards [(isClosed_image_tsupport hg hgt).isOpen_compl.mem_nhds hx] with y hy
  exact chartBump_eq_zero_of_notMem hy

theorem continuous_chartBump (hgc : Continuous g) (hg : HasCompactSupport g)
    (hgt : tsupport g ⊆ φ.target) : Continuous (chartBump φ g) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ φ.source
  · have : chartBump φ g =ᶠ[𝓝 x] g ∘ φ := by
      filter_upwards [φ.open_source.mem_nhds hx] with y hy
      exact chartBump_of_mem hy
    exact (hgc.continuousAt.comp (φ.continuousAt hx)).congr this.symm
  · have hx' : x ∉ φ.symm '' tsupport g := fun h ↦ hx (image_tsupport_subset_source hgt h)
    exact continuousAt_const.congr (chartBump_eventuallyEq_zero hg hgt hx').symm

/-- In another chart `ψ`, a chart bump is as smooth as `g` and the transition map. -/
theorem contDiffAt_chartBump_comp {n : WithTop ℕ∞} (hgd : ContDiff ℝ n g)
    (hg : HasCompactSupport g) (hgt : tsupport g ⊆ φ.target) {z : H} (hz : z ∈ ψ.target)
    (htr : ψ.symm z ∈ φ.source → ContDiffAt ℝ n (φ ∘ ψ.symm) z) :
    ContDiffAt ℝ n (chartBump φ g ∘ ψ.symm) z := by
  by_cases h : ψ.symm z ∈ φ.source
  · have hev : chartBump φ g ∘ ψ.symm =ᶠ[𝓝 z] g ∘ (φ ∘ ψ.symm) := by
      have hO : (ψ.symm.trans φ).source ∈ 𝓝 z :=
        (ψ.symm.trans φ).open_source.mem_nhds (by simp [hz, h])
      filter_upwards [hO] with z' hz'
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        mem_inter_iff, mem_preimage] at hz'
      simp [chartBump_of_mem hz'.2]
    exact (hgd.contDiffAt.comp z (htr h)).congr_of_eventuallyEq hev
  · have h' : ψ.symm z ∉ φ.symm '' tsupport g := fun h' ↦
      h (image_tsupport_subset_source hgt h')
    have hev : chartBump φ g ∘ ψ.symm =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [(ψ.continuousAt_symm hz).eventually
        (chartBump_eventuallyEq_zero hg hgt h')] with z' hz'
      simpa using hz'
    exact contDiffAt_const.congr_of_eventuallyEq hev

omit [T2Space M] in
/-- A smooth bump function in a chart of a given set of charts. -/
structure ChartBump (A : Set (OpenPartialHomeomorph M H)) where
  /-- The chart. -/
  chart : OpenPartialHomeomorph M H
  mem_atlas : chart ∈ A
  /-- The bump function on the model space. -/
  bump : H → ℝ
  contDiff : ContDiff ℝ 2 bump
  hasCompactSupport : HasCompactSupport bump
  tsupport_subset : tsupport bump ⊆ chart.target
  nonneg : ∀ z, 0 ≤ bump z

variable {A : Set (OpenPartialHomeomorph M H)}

omit [T2Space M] in
/-- The sum of the chart bumps of a finite family, a function on `M`. -/
def bumpSum (T : Finset (ChartBump A)) (x : M) : ℝ :=
  ∑ b ∈ T, chartBump b.chart b.bump x

theorem continuous_bumpSum (T : Finset (ChartBump A)) : Continuous (bumpSum T) :=
  continuous_finsetSum _ fun b _ ↦
    continuous_chartBump b.contDiff.continuous b.hasCompactSupport b.tsupport_subset

/-- A compact set covered by the sources of a set of charts has a finite family of chart bumps
whose sum is positive on it. -/
theorem exists_finset_chartBump [FiniteDimensional ℝ H] {K : Set M} (hK : IsCompact K)
    (hKA : ∀ x ∈ K, ∃ φ ∈ A, x ∈ φ.source) :
    ∃ T : Finset (ChartBump A), ∀ x ∈ K, 0 < bumpSum T x := by
  have hloc : ∀ x ∈ K, ∃ b : ChartBump A, 0 < chartBump b.chart b.bump x := by
    intro x hx
    obtain ⟨φ, hφA, hxφ⟩ := hKA x hx
    obtain ⟨g, hgt, hgs, hgd, hgr, hg1⟩ := exists_contDiff_tsupport_subset (n := 2)
      (φ.open_target.mem_nhds (φ.map_source hxφ))
    refine ⟨⟨φ, hφA, g, by exact_mod_cast hgd, hgs, hgt, fun z ↦ (hgr (mem_range_self z)).1⟩, ?_⟩
    simp [chartBump_of_mem hxφ, hg1]
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun b : ChartBump A ↦ {x | 0 < chartBump b.chart b.bump x})
    (fun b ↦ isOpen_lt continuous_const
      (continuous_chartBump b.contDiff.continuous b.hasCompactSupport b.tsupport_subset))
    (fun x hx ↦ by
      obtain ⟨b, hb⟩ := hloc x hx
      exact mem_iUnion.2 ⟨b, hb⟩)
  refine ⟨T, fun x hx ↦ ?_⟩
  obtain ⟨b, hbT, hb⟩ := mem_iUnion₂.1 (hT hx)
  exact lt_of_lt_of_le hb (Finset.single_le_sum (fun b _ ↦ chartBump_nonneg b.nonneg x) hbT)

end ChartBump

section Fibred

variable {M : Type*} [TopologicalSpace M]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A set of charts `A` of `M` with values in `E × F` is a fibred atlas for `π : M → E`, adapted to
`D ⊆ M`, if the first coordinate of every chart is `π`, the transition maps are `C²`, and every chart
either misses `D` or meets it exactly in the points whose second coordinate vanishes. -/
structure IsFibredAtlas (π : M → E) (D : Set M) (A : Set (OpenPartialHomeomorph M (E × F))) :
    Prop where
  fst_eq : ∀ φ ∈ A, ∀ x ∈ φ.source, (φ x).1 = π x
  contDiffOn : ∀ φ ∈ A, ∀ ψ ∈ A, ContDiffOn ℝ 2 (ψ ∘ φ.symm) (φ.symm.trans ψ).source
  adapted : ∀ φ ∈ A, (∀ x ∈ φ.source, x ∉ D) ∨ ∀ x ∈ φ.source, (x ∈ D ↔ (φ x).2 = 0)

namespace IsFibredAtlas

variable {π : M → E} {D : Set M} {A : Set (OpenPartialHomeomorph M (E × F))}
  (hA : IsFibredAtlas π D A)
include hA

theorem contDiffAt_transition {φ ψ : OpenPartialHomeomorph M (E × F)} (hφ : φ ∈ A)
    (hψ : ψ ∈ A) {z : E × F} (hz : z ∈ φ.target) (hz' : φ.symm z ∈ ψ.source) :
    ContDiffAt ℝ 2 (ψ ∘ φ.symm) z :=
  (hA.contDiffOn φ hφ ψ hψ).contDiffAt
    ((φ.symm.trans ψ).open_source.mem_nhds (by simp [hz, hz']))

theorem differentiableAt_transition {φ ψ : OpenPartialHomeomorph M (E × F)} (hφ : φ ∈ A)
    (hψ : ψ ∈ A) {x : M} (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) :
    DifferentiableAt ℝ (ψ ∘ φ.symm) (φ x) :=
  (hA.contDiffAt_transition hφ hψ (φ.map_source hxφ) (by simpa [φ.left_inv hxφ] using hxψ)
    ).differentiableAt (by norm_num)

/-- Chain rule for the derivatives of transition maps. -/
theorem fderiv_transition_comp {φ ψ χ : OpenPartialHomeomorph M (E × F)} (hφ : φ ∈ A)
    (hψ : ψ ∈ A) (hχ : χ ∈ A) {x : M} (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source)
    (hxχ : x ∈ χ.source) :
    (fderiv ℝ (ψ ∘ φ.symm) (φ x)).comp (fderiv ℝ (φ ∘ χ.symm) (χ x)) =
      fderiv ℝ (ψ ∘ χ.symm) (χ x) := by
  have h1 : ψ ∘ χ.symm =ᶠ[𝓝 (χ x)] (ψ ∘ φ.symm) ∘ (φ ∘ χ.symm) := by
    have hO : (χ.symm.trans φ).source ∈ 𝓝 (χ x) :=
      (χ.symm.trans φ).open_source.mem_nhds (by simp [χ.map_source hxχ, χ.left_inv hxχ, hxφ])
    filter_upwards [hO] with w hw
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] at hw
    simp [φ.left_inv hw.2]
  have hpt : (φ ∘ χ.symm) (χ x) = φ x := by simp [χ.left_inv hxχ]
  have d1 : DifferentiableAt ℝ (ψ ∘ φ.symm) ((φ ∘ χ.symm) (χ x)) := by
    rw [hpt]; exact hA.differentiableAt_transition hφ hψ hxφ hxψ
  have d2 : DifferentiableAt ℝ (φ ∘ χ.symm) (χ x) :=
    hA.differentiableAt_transition hχ hφ hxχ hxφ
  rw [h1.fderiv_eq, fderiv_comp _ d1 d2, hpt]

/-- Transition maps preserve the first coordinate, so their derivatives do too. -/
theorem fst_fderiv_transition {φ χ : OpenPartialHomeomorph M (E × F)} (hφ : φ ∈ A)
    (hχ : χ ∈ A) {x : M} (hxφ : x ∈ φ.source) (hxχ : x ∈ χ.source) (w : E × F) :
    (fderiv ℝ (φ ∘ χ.symm) (χ x) w).1 = w.1 := by
  have d2 := hA.differentiableAt_transition hχ hφ hxχ hxφ
  have hev : Prod.fst ∘ (φ ∘ χ.symm) =ᶠ[𝓝 (χ x)] Prod.fst := by
    have hO : (χ.symm.trans φ).source ∈ 𝓝 (χ x) :=
      (χ.symm.trans φ).open_source.mem_nhds (by simp [χ.map_source hxχ, χ.left_inv hxχ, hxφ])
    filter_upwards [hO] with w hw
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] at hw
    simp only [Function.comp_apply]
    rw [hA.fst_eq φ hφ _ hw.2, ← hA.fst_eq χ hχ _ (χ.map_target hw.1), χ.right_inv hw.1]
  have h1 : HasFDerivAt (Prod.fst ∘ (φ ∘ χ.symm))
      ((ContinuousLinearMap.fst ℝ E F).comp (fderiv ℝ (φ ∘ χ.symm) (χ x))) (χ x) :=
    hasFDerivAt_fst.comp _ d2.hasFDerivAt
  have h2 : HasFDerivAt (Prod.fst ∘ (φ ∘ χ.symm)) (ContinuousLinearMap.fst ℝ E F) (χ x) :=
    hasFDerivAt_fst.congr_of_eventuallyEq hev
  have := congrArg (fun L : E × F →L[ℝ] E ↦ L w) (h1.unique h2)
  simpa using this

/-- At a point of `D`, the derivative of a transition map sends horizontal vectors to horizontal
vectors. -/
theorem snd_fderiv_transition {φ χ : OpenPartialHomeomorph M (E × F)} (hφ : φ ∈ A)
    (hχ : χ ∈ A) {x : M} (hxφ : x ∈ φ.source) (hxχ : x ∈ χ.source) (hxD : x ∈ D) (v : E) :
    (fderiv ℝ (φ ∘ χ.symm) (χ x) (v, 0)).2 = 0 := by
  have d2 := hA.differentiableAt_transition hχ hφ hxχ hxφ
  have hχD : ∀ y ∈ χ.source, y ∈ D ↔ (χ y).2 = 0 :=
    (hA.adapted χ hχ).resolve_left fun h ↦ h x hxχ hxD
  have hφD : ∀ y ∈ φ.source, y ∈ D ↔ (φ y).2 = 0 :=
    (hA.adapted φ hφ).resolve_left fun h ↦ h x hxφ hxD
  set w₀ := χ x with hw₀def
  have hw₀ : w₀.2 = 0 := (hχD x hxχ).1 hxD
  set ℓ : ℝ → E × F := fun s ↦ w₀ + s • ((v, 0) : E × F) with hℓdef
  have hℓ : HasDerivAt ℓ ((v, 0) : E × F) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const ((v, 0) : E × F)).const_add w₀
    simp only [id, one_smul] at this
    exact this
  have hℓ0 : ℓ 0 = w₀ := by simp [hℓdef]
  have hT : HasFDerivAt (φ ∘ χ.symm) (fderiv ℝ (φ ∘ χ.symm) w₀) (ℓ 0) := by
    rw [hℓ0]; exact d2.hasFDerivAt
  have h1 := hT.comp_hasDerivAt (0 : ℝ) hℓ
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := F)).comp_hasDerivAt (0 : ℝ) h1
  have hev : (Prod.snd ∘ ((φ ∘ χ.symm) ∘ ℓ)) =ᶠ[𝓝 0] fun _ ↦ (0 : F) := by
    have hO : (χ.symm.trans φ).source ∈ 𝓝 (ℓ 0) := by
      rw [hℓ0]
      exact (χ.symm.trans φ).open_source.mem_nhds (by simp [hw₀def, χ.map_source hxχ,
        χ.left_inv hxχ, hxφ])
    filter_upwards [hℓ.continuousAt.eventually_mem hO] with s hs
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] at hs
    have h2' : (ℓ s).2 = 0 := by simp [hℓdef, hw₀]
    have hD : χ.symm (ℓ s) ∈ D :=
      (hχD _ (χ.map_target hs.1)).2 (by rw [χ.right_inv hs.1]; exact h2')
    exact (hφD _ hs.2).1 hD
  have h3 : HasDerivAt (Prod.snd ∘ ((φ ∘ χ.symm) ∘ ℓ)) (0 : F) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq hev
  simpa using h2.unique h3

/-- The lift, in the chart `φ`, of the constant vector field `v` on `E`: the average, weighted by a
finite family of chart bumps, of the images of the horizontal vector `(v, 0)` under the derivatives
of the transition maps. The argument is a pair (point of `E × F`, parameter `v`). -/
def liftField (T : Finset (ChartBump A)) (φ : OpenPartialHomeomorph M (E × F))
    (q : (E × F) × E) : E × F :=
  (bumpSum T (φ.symm q.1))⁻¹ • ∑ b ∈ T, chartBump b.chart b.bump (φ.symm q.1) •
    fderiv ℝ (φ ∘ b.chart.symm) (b.chart (φ.symm q.1)) (q.2, 0)

omit hA in
theorem liftField_neg (T : Finset (ChartBump A)) (φ : OpenPartialHomeomorph M (E × F))
    (z : E × F) (v : E) : liftField T φ (z, -v) = -liftField T φ (z, v) := by
  have : ((-v, 0) : E × F) = -((v, 0) : E × F) := by simp
  simp only [liftField, this, map_neg, smul_neg, Finset.sum_neg_distrib]

theorem liftField_compat (T : Finset (ChartBump A)) {φ ψ : OpenPartialHomeomorph M (E × F)}
    (hφ : φ ∈ A) (hψ : ψ ∈ A) {x : M} (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) (v : E) :
    fderiv ℝ (ψ ∘ φ.symm) (φ x) (liftField T φ (φ x, v)) = liftField T ψ (ψ x, v) := by
  simp only [liftField, φ.left_inv hxφ, ψ.left_inv hxψ, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hx : x ∈ b.chart.source
  · rw [← hA.fderiv_transition_comp hφ hψ b.mem_atlas hxφ hxψ hx]
    rfl
  · simp [chartBump_of_notMem hx]

theorem liftField_fst (T : Finset (ChartBump A)) {φ : OpenPartialHomeomorph M (E × F)}
    (hφ : φ ∈ A) {x : M} (hxφ : x ∈ φ.source) (hpos : bumpSum T x ≠ 0) (v : E) :
    (liftField T φ (φ x, v)).1 = v := by
  simp only [liftField, φ.left_inv hxφ, Prod.smul_fst, Prod.fst_sum]
  have : ∀ b ∈ T, chartBump b.chart b.bump x •
      (fderiv ℝ (φ ∘ b.chart.symm) (b.chart x) ((v, 0) : E × F)).1 =
        chartBump b.chart b.bump x • v := by
    intro b _
    by_cases hx : x ∈ b.chart.source
    · rw [hA.fst_fderiv_transition hφ b.mem_atlas hxφ hx]
    · simp [chartBump_of_notMem hx]
  rw [Finset.sum_congr rfl this, ← Finset.sum_smul, smul_smul]
  rw [show (bumpSum T x)⁻¹ * ∑ i ∈ T, chartBump i.chart i.bump x = 1 from
    inv_mul_cancel₀ hpos, one_smul]

theorem liftField_snd_of_mem (T : Finset (ChartBump A)) {φ : OpenPartialHomeomorph M (E × F)}
    (hφ : φ ∈ A) {x : M} (hxφ : x ∈ φ.source) (hxD : x ∈ D) (v : E) :
    (liftField T φ (φ x, v)).2 = 0 := by
  simp only [liftField, φ.left_inv hxφ, Prod.smul_snd, Prod.snd_sum]
  rw [Finset.sum_eq_zero, smul_zero]
  intro b _
  by_cases hx : x ∈ b.chart.source
  · rw [hA.snd_fderiv_transition hφ b.mem_atlas hxφ hx hxD, smul_zero]
  · simp [chartBump_of_notMem hx]

variable [T2Space M]

theorem contDiffAt_liftField (T : Finset (ChartBump A)) {φ : OpenPartialHomeomorph M (E × F)}
    (hφ : φ ∈ A) {x : M} (hxφ : x ∈ φ.source) (hpos : bumpSum T x ≠ 0) (v : E) :
    ContDiffAt ℝ 1 (liftField T φ) (φ x, v) := by
  have hz : φ x ∈ φ.target := φ.map_source hxφ
  have hbump : ∀ b ∈ T, ContDiffAt ℝ 2
      (fun q : (E × F) × E ↦ chartBump b.chart b.bump (φ.symm q.1)) (φ x, v) := by
    intro b _
    have := contDiffAt_chartBump_comp b.contDiff b.hasCompactSupport b.tsupport_subset hz
      (fun h ↦ hA.contDiffAt_transition hφ b.mem_atlas hz h)
    exact ContDiffAt.comp (g := chartBump b.chart b.bump ∘ φ.symm) (f := Prod.fst) (φ x, v)
      this contDiffAt_fst
  have hσ : ContDiffAt ℝ 1 (fun q : (E × F) × E ↦ (bumpSum T (φ.symm q.1))⁻¹) (φ x, v) := by
    apply ContDiffAt.inv _ (by simpa [φ.left_inv hxφ] using hpos)
    exact (ContDiffAt.sum fun b hb ↦ hbump b hb).of_le (by norm_num)
  have hterm : ∀ b ∈ T, ContDiffAt ℝ 1 (fun q : (E × F) × E ↦
      chartBump b.chart b.bump (φ.symm q.1) •
        fderiv ℝ (φ ∘ b.chart.symm) (b.chart (φ.symm q.1)) (q.2, 0)) (φ x, v) := by
    intro b hb
    by_cases hx : x ∈ b.chart.source
    · have h1 : ContDiffAt ℝ 1 (fun q : (E × F) × E ↦
          fderiv ℝ (φ ∘ b.chart.symm) (b.chart (φ.symm q.1))) (φ x, v) := by
        have hw : ContDiffAt ℝ 1 (fderiv ℝ (φ ∘ b.chart.symm)) (b.chart (φ.symm (φ x))) := by
          rw [φ.left_inv hxφ]
          exact (hA.contDiffAt_transition b.mem_atlas hφ (b.chart.map_source hx)
            (by simpa [b.chart.left_inv hx] using hxφ)).fderiv_right (by norm_num)
        have hin : ContDiffAt ℝ 1 (fun q : (E × F) × E ↦ b.chart (φ.symm q.1)) (φ x, v) :=
          ((hA.contDiffAt_transition hφ b.mem_atlas hz
            (by simpa [φ.left_inv hxφ] using hx)).comp (φ x, v) contDiffAt_fst).of_le
            (by norm_num)
        exact hw.comp (φ x, v) hin
      have h2 : ContDiffAt ℝ 1 (fun q : (E × F) × E ↦ ((q.2, 0) : E × F)) (φ x, v) :=
        contDiffAt_snd.prodMk contDiffAt_const
      exact ((hbump b hb).of_le (by norm_num)).smul (h1.clm_apply h2)
    · have hx' : φ.symm (φ x) ∉ b.chart.symm '' tsupport b.bump := by
        rw [φ.left_inv hxφ]
        exact fun h ↦ hx (image_tsupport_subset_source b.tsupport_subset h)
      have hev : (fun q : (E × F) × E ↦ chartBump b.chart b.bump (φ.symm q.1) •
          fderiv ℝ (φ ∘ b.chart.symm) (b.chart (φ.symm q.1)) (q.2, 0)) =ᶠ[𝓝 (φ x, v)]
            fun _ ↦ 0 := by
        have hc : ContinuousAt (fun q : (E × F) × E ↦ φ.symm q.1) (φ x, v) :=
          ContinuousAt.comp (g := φ.symm) (f := Prod.fst) (x := (φ x, v))
            (φ.continuousAt_symm hz) continuousAt_fst
        filter_upwards [hc.eventually (chartBump_eventuallyEq_zero b.hasCompactSupport
          b.tsupport_subset hx')] with q hq
        simp only [Pi.zero_apply] at hq
        simp [hq]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  exact hσ.smul (ContDiffAt.sum fun b hb ↦ hterm b hb)

/-- The lift of the constant vector fields of `E` as a parametrized vector field on `M`, defined
where the bump sum is positive. -/
def liftVectorField (T : Finset (ChartBump A)) : ChartVectorField M (E × F) E where
  atlas := A
  domain := {x | 0 < bumpSum T x}
  field := liftField T
  isOpen_domain := isOpen_lt continuous_const (continuous_bumpSum T)
  exists_mem_atlas := by
    intro x hx
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show 0 < bumpSum T x from hx).ne'
    exact ⟨b.chart, b.mem_atlas, mem_source_of_chartBump_ne_zero hb⟩
  contDiffAt := fun _ hφ x hx hxφ v ↦
    hA.contDiffAt_liftField T hφ hxφ (show 0 < bumpSum T x from hx).ne' v
  compat := fun _ hφ _ hψ _ _ hxφ hxψ v ↦
    ⟨_, (hA.differentiableAt_transition hφ hψ hxφ hxψ).hasFDerivAt,
      hA.liftField_compat T hφ hψ hxφ hxψ v⟩

end IsFibredAtlas

end Fibred

end Langlands.Geometry.Ehresmann
