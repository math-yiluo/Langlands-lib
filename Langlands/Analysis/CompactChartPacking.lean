import Langlands.Analysis.HaarPacking
import Langlands.Geometry.Manifold.LinearLieGroup.HaarPullback

/-! # Haar packing with a compact subgroup chart -/

noncomputable section

open MeasureTheory Set Metric
open scoped BigOperators ENNReal Pointwise

set_option autoImplicit false

namespace Langlands.HaarPacking

/-- The closed box with coordinate bounds `ε * scale i`. -/
def chartBox {n : ℕ} (ε : ℝ) (scale : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Icc (fun i => -(ε * scale i)) (fun i => ε * scale i)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (K : Subgroup G) [MeasurableSpace K] [BorelSpace K]
  (μ : Measure G) [μ.IsMulLeftInvariant] [SFinite μ]
  (ν : Measure K) [ν.IsMulLeftInvariant] [SFinite ν]

/-- A compact subgroup neighbourhood conjugated into a compact set bounds the Haar mass
of a translated tube about that subgroup. -/
theorem measure_compact_mul_translate_le (hK : IsCompact (univ : Set K))
    {V : Set K} (hV : IsCompact V) (a : G) {C D : Set G} (hD : IsCompact D)
    (hconj : ∀ v ∈ V, a⁻¹ * (v : G)⁻¹ * a ∈ C) :
    μ ((K : Set G) * (a • D)) * ν V ≤ ν univ * μ (C * D) := by
  have hcomp : IsCompact (((Subtype.val '' V : Set G))⁻¹ * (a • D)) :=
    ((hV.image continuous_subtype_val).inv).mul (hD.smul a)
  have hsub : ((Subtype.val '' V : Set G))⁻¹ * (a • D) ⊆ a • (C * D) := by
    rintro _ ⟨x, hx, y, ⟨d, hd, rfl⟩, rfl⟩
    obtain ⟨v, hv, hval⟩ : x⁻¹ ∈ (Subtype.val '' V : Set G) := hx
    have hxv : x = (v : G)⁻¹ := by rw [hval, inv_inv]
    refine ⟨(a⁻¹ * (v : G)⁻¹ * a) * d, Set.mul_mem_mul (hconj v hv) hd, ?_⟩
    simp only [smul_eq_mul, hxv, mul_assoc, mul_inv_cancel_left]
  have hbase := measure_mul_mul_le K μ ν ((hK.mul hV).isClosed.measurableSet)
    hcomp.isClosed.measurableSet
  have hKimage : (Subtype.val '' (univ : Set K) : Set G) = K := by
    ext g
    exact ⟨fun ⟨k, _, hk⟩ => hk ▸ k.property, fun hg => ⟨⟨g, hg⟩, trivial, rfl⟩⟩
  rw [hKimage] at hbase
  apply hbase.trans
  have hDle : μ (((Subtype.val '' V : Set G))⁻¹ * (a • D)) ≤ μ (C * D) := by
    rw [← measure_smul μ a (C * D)]
    exact measure_mono hsub
  exact mul_le_mul_of_nonneg (measure_mono (subset_univ _)) hDle zero_le zero_le

open LinearLieGroup

/-- For a compact subgroup chart with a positive Haar density, the packing bound
has a factor equal to a fixed constant times the product of the coordinate scales. -/
def CompactChartPackingStatement
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (K : Subgroup G)
    [MeasurableSpace K] [BorelSpace K] (μ : Measure G) [μ.IsMulLeftInvariant] [SFinite μ]
    (ν : Measure K) [ν.IsMulLeftInvariant] [SFinite ν] {n : ℕ} (ψ : (Fin n → ℝ) → K) : Prop :=
  IsCompact (univ : Set K) → Continuous ψ →
    ∀ (r : ℝ) (ρ : (Fin n → ℝ) → ℝ), 0 < r → Continuous ρ →
      (∀ x ∈ ball 0 r, 0 < ρ x) → InjOn ψ (ball 0 r) →
      IsChartDensity ν ψ (ball 0 r) ρ →
      ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧
        ∀ (scale : Fin n → ℝ), (∀ i, 0 ≤ scale i ∧ scale i ≤ 1) →
        ∀ (a : G) (C D : Set G), IsCompact D →
          (∀ x ∈ chartBox ε scale, a⁻¹ * (ψ x : G)⁻¹ * a ∈ C) →
          μ ((K : Set G) * (a • D)) * ENNReal.ofReal (c * ∏ i, scale i) ≤
            ν univ * μ (C * D)

theorem compactChartPacking {n : ℕ} (ψ : (Fin n → ℝ) → K) :
    CompactChartPackingStatement K μ ν ψ := by
  intro hK hψ r ρ hr hρ hpos hinj hdensity
  let ε := r / 2
  have hε : 0 < ε := half_pos hr
  have hsmall : closedBall (0 : Fin n → ℝ) ε ⊆ ball 0 r :=
    closedBall_subset_ball (half_lt_self hr)
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0 : Fin n → ℝ) ε).exists_isMinOn
    ⟨0, mem_closedBall_self hε.le⟩ hρ.continuousOn
  have hpos₀ := hpos x₀ (hsmall hx₀)
  refine ⟨ε, hε, ρ x₀ * (2 * ε) ^ n, by positivity, ?_⟩
  intro scale hscale a C D hD hconj
  set B := chartBox ε scale
  have hsub : B ⊆ closedBall (0 : Fin n → ℝ) ε := by
    intro x hx
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hε.le]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have hi : ε * scale i ≤ ε := mul_le_of_le_one_right hε.le (hscale i).2
    exact ⟨(neg_le_neg hi).trans (hx.1 i), (hx.2 i).trans hi⟩
  have hB : IsCompact B := isCompact_Icc
  have hv : volume B = ENNReal.ofReal ((2 * ε) ^ n * ∏ i, scale i) := by
    change volume (chartBox ε scale) = _
    rw [chartBox, Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg
      (fun i _ => sub_nonneg.mpr (neg_le_self (mul_nonneg hε.le (hscale i).1)))]
    congr 1
    simp only [sub_neg_eq_add, ← two_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, mul_pow, mul_assoc]
  have hmass : ENNReal.ofReal ((ρ x₀ * (2 * ε) ^ n) * ∏ i, scale i) ≤ ν (ψ '' B) := by
    have hb' := hsub.trans hsmall
    rw [hdensity B hb' hB.isClosed.measurableSet (hinj.mono hb'), mul_assoc,
      ENNReal.ofReal_mul hpos₀.le, ← hv, ← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hB.isClosed.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (hmin (hsub hx))
  have hpack := measure_compact_mul_translate_le K μ ν hK (hB.image hψ) a hD
    (C := C) (by rintro _ ⟨x, hx, rfl⟩; exact hconj x hx)
  exact (mul_le_mul_of_nonneg_left hmass zero_le).trans hpack

end Langlands.HaarPacking
