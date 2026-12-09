import Langlands.MathlibBase

/-! # Volumes of lattice images under ultrametric local group charts -/

noncomputable section

open MeasureTheory Pointwise

set_option autoImplicit false

namespace Langlands.HarmonicAnalysis

section Cosets

variable {W : Type*} [AddCommGroup W] {X Y : AddSubgroup W}

/-- A chosen representative in `W` of a coset of `Y` in `X`. -/
def cosetRep (q : X ⧸ Y.addSubgroupOf X) : W :=
  ((Quotient.out q : X) : W)

theorem cosetRep_mem (q : X ⧸ Y.addSubgroupOf X) : cosetRep q ∈ X :=
  (Quotient.out q : X).2

/-- Every element of `X` differs from one of the coset representatives by an element of `Y`. -/
theorem exists_sub_cosetRep_mem {a : W} (ha : a ∈ X) :
    ∃ q : X ⧸ Y.addSubgroupOf X, a - cosetRep q ∈ Y := by
  refine ⟨((⟨a, ha⟩ : X) : X ⧸ Y.addSubgroupOf X), ?_⟩
  have h := QuotientAddGroup.out_eq' ((⟨a, ha⟩ : X) : X ⧸ Y.addSubgroupOf X)
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
  rw [sub_eq_neg_add]
  simpa [cosetRep] using h

/-- Coset representatives that differ by an element of `Y` are equal. -/
theorem eq_of_cosetRep_sub_mem {q q' : X ⧸ Y.addSubgroupOf X}
    (h : cosetRep q - cosetRep q' ∈ Y) : q = q' := by
  rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' q', QuotientAddGroup.eq,
    AddSubgroup.mem_addSubgroupOf]
  have h' : -(cosetRep q - cosetRep q') ∈ Y := Y.neg_mem h
  rw [neg_sub, sub_eq_neg_add] at h'
  simpa [cosetRep] using h'

end Cosets

section Additive

variable {W : Type*} [AddCommGroup W] [MeasurableSpace W] [MeasurableAdd W]

/-- **Index and invariant measure.** For additive subgroups `Y ≤ X` with finitely many cosets
and `Y` measurable, an invariant measure gives `X` the measure of `Y` times the index. -/
theorem measure_addSubgroup_eq_card_mul (ν : Measure W) [ν.IsAddLeftInvariant]
    {X Y : AddSubgroup W} (hYX : Y ≤ X) [Finite (X ⧸ Y.addSubgroupOf X)]
    (hmeas : MeasurableSet (Y : Set W)) :
    ν (X : Set W) = Nat.card (X ⧸ Y.addSubgroupOf X) * ν (Y : Set W) := by
  classical
  have := Fintype.ofFinite (X ⧸ Y.addSubgroupOf X)
  have hU : (X : Set W) = ⋃ q : X ⧸ Y.addSubgroupOf X, cosetRep q +ᵥ (Y : Set W) := by
    ext a
    simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · intro ha
      obtain ⟨q, hq⟩ := exists_sub_cosetRep_mem (Y := Y) ha
      exact ⟨q, a - cosetRep q, hq, add_sub_cancel _ _⟩
    · rintro ⟨q, y, hy, rfl⟩
      exact X.add_mem (cosetRep_mem q) (hYX hy)
  have hD : Pairwise (Function.onFun Disjoint
      fun q : X ⧸ Y.addSubgroupOf X => cosetRep q +ᵥ (Y : Set W)) := by
    intro q q' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro a ⟨y, hy, rfl⟩ ⟨y', hy', hyy⟩
    apply hne
    apply eq_of_cosetRep_sub_mem
    have : cosetRep q - cosetRep q' = y' - y := by
      simp only [vadd_eq_add] at hyy
      rw [sub_eq_sub_iff_add_eq_add, ← hyy, add_comm]
    rw [this]
    exact Y.sub_mem hy' hy
  rw [hU, measure_iUnion hD fun q => hmeas.const_vadd _, tsum_fintype]
  simp only [measure_vadd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

end Additive

/-- The image of a set of coordinates under a chart relation. -/
def chartImage {W G : Type*} (R : W → G → Prop) (X : Set W) : Set G :=
  {g | ∃ a ∈ X, R a g}

section Chart

variable {W G : Type*} [NormedAddCommGroup W] [IsUltrametricDist W] [Group G]

/-- A local group chart on the closed ball of radius `r` of an ultrametric normed group: every
coordinate in the ball has a point, distinct coordinates have distinct points, and the group
law deviates from addition by at most the size of the varying argument. -/
structure IsUltrametricGroupChart (R : W → G → Prop) (r : ℝ) : Prop where
  exists_point : ∀ a, ‖a‖ ≤ r → ∃ g, R a g
  injective : ∀ a a' g, ‖a‖ ≤ r → ‖a'‖ ≤ r → R a g → R a' g → a = a'
  mul : ∀ a a' g g', ‖a‖ ≤ r → ‖a'‖ ≤ r → R a g → R a' g' →
    ∃ w, R w (g * g') ∧ ‖w - (a + a')‖ ≤ ‖a'‖
  inv_mul : ∀ a a' g g', ‖a‖ ≤ r → ‖a'‖ ≤ r → R a g → R a' g' →
    ∃ w, R w (g⁻¹ * g') ∧ ‖w - (a' - a)‖ ≤ ‖a' - a‖

variable {R : W → G → Prop} {r ρ : ℝ}

/-- **Cosets in the chart.** The image of a translate `c + Y` of a closed ball `Y` inside a
subgroup `X` of the chart ball is the left translate of the image of `Y` by the point of `c`. -/
theorem IsUltrametricGroupChart.chartImage_vadd (hR : IsUltrametricGroupChart R r)
    {X Y : AddSubgroup W} (hX : ∀ a ∈ X, ‖a‖ ≤ r) (hYX : Y ≤ X) (hY : ∀ a, a ∈ Y ↔ ‖a‖ ≤ ρ)
    {c : W} (hc : c ∈ X) {gc : G} (hgc : R c gc) :
    chartImage R (c +ᵥ (Y : Set W)) = gc • chartImage R (Y : Set W) := by
  ext g
  simp only [chartImage, Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe, Set.mem_smul_set,
    Set.mem_ofPred_eq, smul_eq_mul]
  constructor
  · rintro ⟨w, ⟨y, hy, rfl⟩, hw⟩
    have hyX := hYX hy
    obtain ⟨w', hw', hdev⟩ :=
      hR.inv_mul c (c + y) gc g (hX c hc) (hX _ (X.add_mem hc hyX)) hgc hw
    refine ⟨gc⁻¹ * g, ⟨w', ?_, hw'⟩, mul_inv_cancel_left gc g⟩
    rw [hY]
    rw [add_sub_cancel_left] at hdev
    calc ‖w'‖ = ‖(w' - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ max ‖w' - y‖ ‖y‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ ‖y‖ := max_le hdev le_rfl
      _ ≤ ρ := (hY y).mp hy
  · rintro ⟨h, ⟨y, hy, hyh⟩, rfl⟩
    have hyX := hYX hy
    obtain ⟨w, hw, hdev⟩ := hR.mul c y gc h (hX c hc) (hX y hyX) hgc hyh
    refine ⟨w, ⟨w - c, ?_, add_sub_cancel _ _⟩, hw⟩
    rw [hY]
    calc ‖w - c‖ = ‖(w - (c + y)) + y‖ := by congr 1; abel
      _ ≤ max ‖w - (c + y)‖ ‖y‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ ‖y‖ := max_le hdev le_rfl
      _ ≤ ρ := (hY y).mp hy

/-- **Index and chart volumes.** For a closed ball `Y` inside a subgroup `X` of the chart ball
with finitely many cosets, a left invariant measure gives the image of `X` the measure of the
image of `Y` times the index. -/
theorem IsUltrametricGroupChart.measure_chartImage [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (hR : IsUltrametricGroupChart R r)
    {X Y : AddSubgroup W} (hX : ∀ a ∈ X, ‖a‖ ≤ r) (hYX : Y ≤ X) (hY : ∀ a, a ∈ Y ↔ ‖a‖ ≤ ρ)
    [Finite (X ⧸ Y.addSubgroupOf X)] (hmeas : MeasurableSet (chartImage R (Y : Set W))) :
    μ (chartImage R (X : Set W)) =
      Nat.card (X ⧸ Y.addSubgroupOf X) * μ (chartImage R (Y : Set W)) := by
  classical
  have := Fintype.ofFinite (X ⧸ Y.addSubgroupOf X)
  choose gq hgq using fun q : X ⧸ Y.addSubgroupOf X =>
    hR.exists_point (cosetRep q) (hX _ (cosetRep_mem q))
  have hcos : ∀ q, chartImage R (cosetRep q +ᵥ (Y : Set W)) = gq q • chartImage R (Y : Set W) :=
    fun q => hR.chartImage_vadd hX hYX hY (cosetRep_mem q) (hgq q)
  have hU : chartImage R (X : Set W) =
      ⋃ q : X ⧸ Y.addSubgroupOf X, gq q • chartImage R (Y : Set W) := by
    ext g
    simp only [Set.mem_iUnion, ← hcos]
    simp only [chartImage, Set.mem_ofPred_eq, Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe]
    constructor
    · rintro ⟨a, ha, hag⟩
      obtain ⟨q, hq⟩ := exists_sub_cosetRep_mem (Y := Y) ha
      exact ⟨q, a, ⟨a - cosetRep q, hq, add_sub_cancel _ _⟩, hag⟩
    · rintro ⟨q, a, ⟨y, hy, rfl⟩, hag⟩
      exact ⟨_, X.add_mem (cosetRep_mem q) (hYX hy), hag⟩
  have hD : Pairwise (Function.onFun Disjoint
      fun q : X ⧸ Y.addSubgroupOf X => gq q • chartImage R (Y : Set W)) := by
    intro q q' hne
    rw [Function.onFun, ← hcos, ← hcos, Set.disjoint_left]
    rintro g ⟨a, ⟨y, hy, rfl⟩, hag⟩ ⟨a', ⟨y', hy', rfl⟩, hag'⟩
    apply hne
    apply eq_of_cosetRep_sub_mem
    simp only [vadd_eq_add] at hag hag'
    have hmem : ∀ (q : X ⧸ Y.addSubgroupOf X) (y : W), y ∈ Y → ‖cosetRep q + y‖ ≤ r :=
      fun q y hy =>
      hX _ (X.add_mem (cosetRep_mem q) (hYX hy))
    have he := hR.injective _ _ g (hmem q y hy) (hmem q' y' hy') hag hag'
    have : cosetRep q - cosetRep q' = y' - y := by
      rw [sub_eq_sub_iff_add_eq_add, he, add_comm]
    rw [this]
    exact Y.sub_mem hy' hy
  rw [hU, measure_iUnion hD fun q => hmeas.const_smul _, tsum_fintype]
  simp only [measure_smul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

end Chart

end Langlands.HarmonicAnalysis
