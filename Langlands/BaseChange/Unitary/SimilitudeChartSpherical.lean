import Langlands.BaseChange.Unitary.SimilitudeLevelCenter

/-! # Spherical extensions of chart test functions

See `SimilitudeChartSpherical.md`.
-/

noncomputable section

set_option autoImplicit false

open Topology Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.Unitary

section Abstract

variable {P : Type*} [Group P] [TopologicalSpace P] (J K : Subgroup P)

/-- The function on `P` that takes the value `f x` on the double coset `K x K` of a point
`x` of the subgroup `J`, and vanishes off these double cosets. -/
def chartDoubleCosetExtension (f : J → ℂ) (y : P) : ℂ := by
  classical
  exact if h : ∃ x : J, y ∈ DoubleCoset.doubleCoset x.val (K : Set P) K then f h.choose else 0

variable {J K}

omit [TopologicalSpace P] in
theorem mul_mem_doubleCoset_left {k y x : P} (hk : k ∈ K)
    (hy : y ∈ DoubleCoset.doubleCoset x (K : Set P) K) :
    k * y ∈ DoubleCoset.doubleCoset x (K : Set P) K := by
  obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
  exact DoubleCoset.mem_doubleCoset.mpr ⟨k * a, K.mul_mem hk ha, b, hb, by simp only [mul_assoc]⟩

omit [TopologicalSpace P] in
theorem mul_mem_doubleCoset_right {k y x : P} (hk : k ∈ K)
    (hy : y ∈ DoubleCoset.doubleCoset x (K : Set P) K) :
    y * k ∈ DoubleCoset.doubleCoset x (K : Set P) K := by
  obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
  exact DoubleCoset.mem_doubleCoset.mpr ⟨a, ha, b * k, K.mul_mem hb hk, by simp only [mul_assoc]⟩

variable (hres : AmbientDoubleCosetRestricts J K) {f : SchwartzBruhat J}
  (hf : f ∈ Hecke.TestFunction.biInvariant (K.subgroupOf J) (K.subgroupOf J))
include hres hf

/-- A bi-invariant chart function takes equal values at chart points in one ambient double
coset. -/
theorem chart_apply_eq_of_mem_doubleCoset {x x' : J}
    (h : x'.val ∈ DoubleCoset.doubleCoset x.val (K : Set P) K) : f x' = f x := by
  have h' : x' ∈ J.subtype ⁻¹' DoubleCoset.doubleCoset x.val (K : Set P) K := h
  rw [hres x] at h'
  obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp h'
  exact (hf.2 ⟨b, hb⟩ (a * x)).trans (hf.1 ⟨a, ha⟩ x)

theorem chartDoubleCosetExtension_apply_of_mem (x : J) {y : P}
    (hy : y ∈ DoubleCoset.doubleCoset x.val (K : Set P) K) :
    chartDoubleCosetExtension J K f y = f x := by
  have h : ∃ x : J, y ∈ DoubleCoset.doubleCoset x.val (K : Set P) K := ⟨x, hy⟩
  unfold chartDoubleCosetExtension
  simp only [h, ↓reduceDIte]
  apply chart_apply_eq_of_mem_doubleCoset hres hf
  rw [← DoubleCoset.doubleCoset_eq_of_mem hy, DoubleCoset.doubleCoset_eq_of_mem h.choose_spec]
  exact DoubleCoset.mem_doubleCoset_self _ _ _

omit hres hf in
theorem chartDoubleCosetExtension_apply_of_not {y : P}
    (h : ¬ ∃ x : J, y ∈ DoubleCoset.doubleCoset x.val (K : Set P) K) :
    chartDoubleCosetExtension J K f y = 0 := by
  unfold chartDoubleCosetExtension
  simp only [h, ↓reduceDIte]

theorem chartDoubleCosetExtension_mul_left {k : P} (hk : k ∈ K) (y : P) :
    chartDoubleCosetExtension J K f (k * y) = chartDoubleCosetExtension J K f y := by
  by_cases h : ∃ x : J, y ∈ DoubleCoset.doubleCoset x.val (K : Set P) K
  · obtain ⟨x, hx⟩ := h
    rw [chartDoubleCosetExtension_apply_of_mem hres hf x hx,
      chartDoubleCosetExtension_apply_of_mem hres hf x (mul_mem_doubleCoset_left hk hx)]
  · rw [chartDoubleCosetExtension_apply_of_not h, chartDoubleCosetExtension_apply_of_not]
    rintro ⟨x, hx⟩
    have h' := mul_mem_doubleCoset_left (K.inv_mem hk) hx
    rw [inv_mul_cancel_left] at h'
    exact h ⟨x, h'⟩

theorem chartDoubleCosetExtension_mul_right {k : P} (hk : k ∈ K) (y : P) :
    chartDoubleCosetExtension J K f (y * k) = chartDoubleCosetExtension J K f y := by
  by_cases h : ∃ x : J, y ∈ DoubleCoset.doubleCoset x.val (K : Set P) K
  · obtain ⟨x, hx⟩ := h
    rw [chartDoubleCosetExtension_apply_of_mem hres hf x hx,
      chartDoubleCosetExtension_apply_of_mem hres hf x (mul_mem_doubleCoset_right hk hx)]
  · rw [chartDoubleCosetExtension_apply_of_not h, chartDoubleCosetExtension_apply_of_not]
    rintro ⟨x, hx⟩
    have h' := mul_mem_doubleCoset_right (K.inv_mem hk) hx
    rw [mul_inv_cancel_right] at h'
    exact h ⟨x, h'⟩

theorem isLocallyConstant_chartDoubleCosetExtension [ContinuousMul P] (hKo : IsOpen (K : Set P)) :
    IsLocallyConstant (chartDoubleCosetExtension J K f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hU : IsOpen {y : P | x⁻¹ * y ∈ K} := hKo.preimage (continuous_const.mul continuous_id)
  have hx : x ∈ {y : P | x⁻¹ * y ∈ K} := by
    change x⁻¹ * x ∈ K
    rw [inv_mul_cancel]
    exact K.one_mem
  filter_upwards [hU.mem_nhds hx] with y hy
  calc chartDoubleCosetExtension J K f y =
        chartDoubleCosetExtension J K f (x * (x⁻¹ * y)) := by rw [mul_inv_cancel_left]
    _ = chartDoubleCosetExtension J K f x := chartDoubleCosetExtension_mul_right hres hf hy x

theorem hasCompactSupport_chartDoubleCosetExtension [ContinuousMul P] (hKo : IsOpen (K : Set P))
    (hKc : IsCompact (K : Set P)) :
    HasCompactSupport (chartDoubleCosetExtension J K f) := by
  obtain ⟨t, ht⟩ := (HasCompactSupport.isCompact f.2.2).elim_finite_subcover
    (fun x : J => {y : J | (x : P)⁻¹ * (y : P) ∈ K})
    (fun x => hKo.preimage (continuous_const.mul continuous_subtype_val))
    (fun y _ => Set.mem_iUnion.mpr ⟨y, by
      change (y : P)⁻¹ * (y : P) ∈ K
      rw [inv_mul_cancel]
      exact K.one_mem⟩)
  have hsub : Function.support (chartDoubleCosetExtension J K f) ⊆
      ⋃ x ∈ t, DoubleCoset.doubleCoset (x : P) (K : Set P) K := by
    intro y hy
    by_cases h : ∃ x : J, y ∈ DoubleCoset.doubleCoset x.val (K : Set P) K
    · obtain ⟨x, hx⟩ := h
      have hfx : f x ≠ 0 := by
        rw [Function.mem_support, chartDoubleCosetExtension_apply_of_mem hres hf x hx] at hy
        exact hy
      obtain ⟨x', hx't, hxx'⟩ := Set.mem_iUnion₂.mp (ht (subset_tsupport _ hfx))
      have hxx'' : (x' : P)⁻¹ * (x : P) ∈ K := hxx'
      refine Set.mem_iUnion₂.mpr ⟨x', hx't, ?_⟩
      have hxmem : (x : P) ∈ DoubleCoset.doubleCoset (x' : P) (K : Set P) K :=
        DoubleCoset.mem_doubleCoset.mpr ⟨1, K.one_mem, _, hxx'', by
          rw [one_mul, mul_inv_cancel_left]⟩
      rw [← DoubleCoset.doubleCoset_eq_of_mem hxmem]
      exact hx
    · exact absurd (chartDoubleCosetExtension_apply_of_not h) hy
  have hcK : IsCompact (⋃ x ∈ t, DoubleCoset.doubleCoset (x : P) (K : Set P) K) :=
    t.isCompact_biUnion fun x _ => (hKc.mul isCompact_singleton).mul hKc
  have hclosed : IsClosed (Function.support (chartDoubleCosetExtension J K f)) :=
    ((isLocallyConstant_chartDoubleCosetExtension hres hf hKo).isOpen_fiber 0).isClosed_compl
  unfold HasCompactSupport tsupport
  rw [hclosed.closure_eq]
  exact hcK.of_isClosed_subset hclosed hsub

omit hres hf in
/-- A bi-invariant chart test function has a spherical extension to the ambient group when
the level is compact open and the ambient double cosets through the chart restrict to the
chart double cosets. -/
theorem exists_isChartSphericalExtension [ContinuousMul P] (hKo : IsOpen (K : Set P))
    (hKc : IsCompact (K : Set P)) (hres : AmbientDoubleCosetRestricts J K)
    (f : SchwartzBruhat J)
    (hf : f ∈ Hecke.TestFunction.biInvariant (K.subgroupOf J) (K.subgroupOf J)) :
    ∃ F, IsChartSphericalExtension J K f F := by
  let F : SchwartzBruhat P := ⟨chartDoubleCosetExtension J K f,
    isLocallyConstant_chartDoubleCosetExtension hres hf hKo,
    hasCompactSupport_chartDoubleCosetExtension hres hf hKo hKc⟩
  refine ⟨F, ⟨fun k y => chartDoubleCosetExtension_mul_left hres hf k.property y,
    fun k y => chartDoubleCosetExtension_mul_right hres hf k.property y⟩,
    fun x y hy => chartDoubleCosetExtension_apply_of_mem hres hf x hy, fun y hy => ?_⟩
  by_cases h : ∃ x : J, y ∈ DoubleCoset.doubleCoset x.val (K : Set P) K
  · exact Set.mem_iUnion.mpr h
  · exact absurd (chartDoubleCosetExtension_apply_of_not h) hy

end Abstract

section Chart

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)

namespace SimilitudeChartDatum

theorem isOpen_K₀ [Finite I] : IsOpen (D.K₀ : Set D.P₀) := by
  rw [SimilitudeChartDatum.K₀, Subgroup.coe_pi]
  exact isOpen_set_pi Set.finite_univ fun i _ => (D.relative i).base.K.openSubgroup.isOpen

theorem isOpen_Kₑ [Finite I] : IsOpen (D.Kₑ : Set D.Pₑ) := by
  rw [SimilitudeChartDatum.Kₑ, Subgroup.coe_pi]
  exact isOpen_set_pi Set.finite_univ fun i _ => (D.relative i).upper.K.openSubgroup.isOpen

theorem isCompact_K₀ : IsCompact (D.K₀ : Set D.P₀) := by
  rw [SimilitudeChartDatum.K₀, Subgroup.coe_pi]
  exact isCompact_univ_pi fun i => (D.relative i).base.K.isCompact

theorem isCompact_Kₑ : IsCompact (D.Kₑ : Set D.Pₑ) := by
  rw [SimilitudeChartDatum.Kₑ, Subgroup.coe_pi]
  exact isCompact_univ_pi fun i => (D.relative i).upper.K.isCompact

/-- Every test function of the ordinary chart Hecke algebra has a spherical extension to the
ordinary product. -/
theorem exists_sphericalExtension₀ [Finite I] (c : ChartMultiplierConstraint)
    (f : SchwartzBruhat (D.J₀ c)) (hf : f ∈ D.Hecke₀ c) :
    ∃ F, IsChartSphericalExtension (D.J₀ c) D.K₀ f F :=
  exists_isChartSphericalExtension D.isOpen_K₀ D.isCompact_K₀
    (D.ambientDoubleCosetRestricts₀ c) f hf

set_option synthInstance.maxHeartbeats 100000 in
/-- Every test function of the extension chart Hecke algebra has a spherical extension to the
extension product. -/
theorem exists_sphericalExtensionₑ [Finite I] (c : ChartMultiplierConstraint)
    (φ : SchwartzBruhat (D.Jₑ c)) (hφ : φ ∈ D.Heckeₑ c) :
    ∃ Φ, IsChartSphericalExtension (D.Jₑ c) D.Kₑ φ Φ :=
  exists_isChartSphericalExtension D.isOpen_Kₑ D.isCompact_Kₑ
    (D.ambientDoubleCosetRestrictsₑ c) φ hφ

end SimilitudeChartDatum

end Chart

end Langlands.BaseChange.Unitary
