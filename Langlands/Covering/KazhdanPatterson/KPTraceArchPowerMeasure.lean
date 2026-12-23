import Langlands.Covering.KazhdanPatterson.KPTraceArchPowerCentre
import Langlands.Covering.KazhdanPatterson.KPSectionSplitOrbit

/-! # Power maps on archimedean multiplicative Haar measures -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure Filter _root_.Topology NumberField
open scoped NNReal ENNReal

private theorem annulus_measure {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (ρ : G →* ℝ) (hρ : Continuous ρ) (u : G) (hu : ρ u = 2) (k : ℕ) :
    μ (ρ ⁻¹' Set.Ico 1 (4 ^ k)) = (k : ℝ≥0∞) * μ (ρ ⁻¹' Set.Ico 1 4) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    have h2 : (4 : ℝ) ^ k ≤ 4 ^ (k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : ρ ((u ^ 2) ^ k) = 4 ^ k := by rw [map_pow,map_pow,hu]; norm_num
    have he : μ (ρ ⁻¹' Set.Ico (4 ^ k) (4 ^ (k+1))) = μ (ρ ⁻¹' Set.Ico 1 4) := by
      rw [← measure_preimage_mul μ ((u ^ 2) ^ k) (ρ ⁻¹' Set.Ico (4 ^ k) (4 ^ (k+1)))]
      congr 1
      ext x
      have hp : (0 : ℝ) < 4 ^ k := by positivity
      simp only [Set.mem_preimage,Set.mem_Ico,map_mul]
      rw [h3, pow_succ (4 : ℝ)]
      exact and_congr (by simp [hp])
        (mul_lt_mul_iff_right₀ hp)
    rw [← Set.Ico_union_Ico_eq_Ico h1 h2,Set.preimage_union,
      measure_union _ (hρ.measurable measurableSet_Ico),ih,he,Nat.cast_succ,add_mul,one_mul]
    exact Set.disjoint_left.mpr fun _ hx hy => (not_lt.mpr hy.1) hx.2

private theorem map_pow_of_radius {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (ρ : G →* ℝ) (hρ : Continuous ρ) (hpos : ∀ x, 0 ≤ ρ x)
    (u : G) (hu : ρ u = 2) (hc : IsCompact (ρ ⁻¹' Set.Icc 1 4)) (d : ℕ) (hd : 0 < d)
    (hs : Function.Surjective (fun x : G => x ^ d)) (hf : Set.Finite ((powMonoidHom (α := G) d).ker : Set G)) :
    μ.map (fun x => x ^ d) = (d : ℝ≥0)⁻¹ • μ := by
  let f := powMonoidHom (α := G) d
  have hcont : Continuous f := continuous_pow d
  have hp := Global.isProperMap_groupHom_of_finiteKernel hcont (f.isOpenMap_of_sigmaCompact hs hcont) hs hf
  have hm := isHaarMeasure_map μ f hcont hs (isProperMap_iff_tendsto_cocompact.mp hp).2
  let b := haarScalarFactor (μ.map f) μ
  have hb : μ.map f = b • μ := isMulLeftInvariant_eq_smul (μ.map f) μ
  let U := ρ ⁻¹' Set.Ico 1 4
  have hu₀ : U ∈ 𝓝 u := hρ.continuousAt (Ico_mem_nhds (by rw [hu];norm_num) (by rw [hu];norm_num))
  have ht : μ U ≠ ⊤ := ((measure_mono (Set.preimage_mono Set.Ico_subset_Icc_self)).trans_lt hc.measure_lt_top).ne
  have hn : μ U ≠ 0 := (μ.measure_pos_of_mem_nhds hu₀).ne'
  have he : f ⁻¹' (ρ ⁻¹' Set.Ico 1 (4 ^ d)) = U := by
    ext x
    change (1 ≤ ρ (x ^ d) ∧ ρ (x ^ d) < 4 ^ d) ↔ (1 ≤ ρ x ∧ ρ x < 4)
    rw [map_pow,one_le_pow_iff_of_nonneg (hpos x) hd.ne',pow_lt_pow_iff_left₀ (hpos x) (by norm_num) hd.ne']
  have h := congrArg (fun ν : Measure G => ν (ρ ⁻¹' Set.Ico 1 (4 ^ d))) hb
  rw [Measure.map_apply hcont.measurable (hρ.measurable measurableSet_Ico),he,
    ← Measure.coe_nnreal_smul,Measure.smul_apply, smul_eq_mul, annulus_measure μ ρ hρ u hu d,
    ← mul_assoc] at h
  have hb' : (b : ℝ≥0∞) * d = 1 := (ENNReal.mul_left_inj hn ht).mp (h.symm.trans (one_mul _).symm)
  have he' : b * (d : ℝ≥0) = 1 := by exact_mod_cast hb'
  have he'' : b = (d : ℝ≥0)⁻¹ := eq_inv_of_mul_eq_one_left he'
  exact hb.trans (by rw [he''])

open private positiveUnitPower from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry

theorem kpTrace_positive_map_pow [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ]
    (μ : Measure ℝ≥0ˣ) [μ.IsHaarMeasure] (d : ℕ) (hd : 0 < d) :
    μ.map (fun x => x ^ d) = (d : ℝ≥0)⁻¹ • μ := by
  have : SecondCountableTopology ℝ≥0ˣ :=
    (Units.isEmbedding_val₀ : Topology.IsEmbedding (Units.val : ℝ≥0ˣ → ℝ≥0)).secondCountableTopology
  have : LocallyCompactSpace ℝ≥0ˣ := by
    let : LocallyCompactSpace { a : ℝ // 0 < a } := (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace
    exact (Nonneg.unitsHomeomorphPos ℝ).isOpenEmbedding.locallyCompactSpace
  let ρ : ℝ≥0ˣ →* ℝ := {
    toFun := fun x => x.val
    map_mul' := fun _ _ => rfl
    map_one' := rfl }
  let u := Units.mk0 (2 : ℝ≥0) (by norm_num)
  refine map_pow_of_radius μ ρ (NNReal.continuous_coe.comp Units.continuous_val)
    (fun x => x.val.property) u (by change ((2 : ℝ≥0) : ℝ) = 2; norm_num) ?_ d hd
    (positiveUnitPower d hd.ne').surjective ?_
  · have he : ρ ⁻¹' Set.Icc 1 4 = Units.val ⁻¹' Set.Icc (1 : ℝ≥0) 4 := by
      ext x
      change (1 ≤ (x.val : ℝ) ∧ (x.val : ℝ) ≤ 4) ↔ (1 ≤ x.val ∧ x.val ≤ 4)
      norm_cast
    rw [he]
    refine Units.isEmbedding_val₀.isInducing.isCompact_preimage' isCompact_Icc fun x hx => ?_
    exact ⟨Units.mk0 x (zero_lt_one.trans_le hx.1).ne',rfl⟩
  · refine (Set.finite_singleton 1).subset fun x hx => (positiveUnitPower d hd.ne').injective ?_
    exact (MonoidHom.mem_ker.mp hx).trans (one_pow d).symm

namespace KPArchRadial.ComplexPlace
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] (v : InfinitePlace K)
set_option quotPrecheck false
local notation "F" => KTheory.placeCompletion K (Sum.inr v)

theorem completion_map_pow [MeasurableSpace Fˣ] [BorelSpace Fˣ] (μ : Measure Fˣ)
    [μ.IsHaarMeasure] (d : ℕ) (hd : 0 < d) :
    μ.map (fun x => x ^ d) = (d : ℝ≥0)⁻¹ • μ := by
  obtain ⟨_,_⟩ := completion_units_topology v
  let e : F ≃+* ℂ := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex v)
  have he : Continuous e := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
    (IsTotallyComplex.isComplex v)).continuous
  have hi : Continuous e.symm := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
    (IsTotallyComplex.isComplex v)).symm.continuous
  let ρ : Fˣ →* ℝ := {
    toFun := fun x => ‖e x.val‖
    map_mul' := fun x y => by rw [Units.val_mul,map_mul,norm_mul]
    map_one' := by rw [Units.val_one,map_one,norm_one] }
  let u := Units.mk0 (e.symm 2) (by simp)
  refine map_pow_of_radius μ ρ (he.comp Units.continuous_val).norm (fun x => norm_nonneg (e x.val))
    u (by change ‖e (e.symm 2)‖ = 2; rw [e.apply_symm_apply]; norm_num) ?_ d hd
      (completion_pow_surjective v d hd) ?_
  · let T := (fun z : ℂ => ‖z‖) ⁻¹' Set.Icc 1 4
    have hc : IsCompact T := by
      apply (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset
        (isClosed_Icc.preimage continuous_norm)
      intro x hx
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hx.2
    have hk : IsCompact (e ⁻¹' T) := by
      have ht : e ⁻¹' T = e.symm '' T := by
        ext x
        constructor
        · exact fun hx => ⟨e x,hx,e.symm_apply_apply x⟩
        · rintro ⟨y,hy,rfl⟩
          simpa only [Set.mem_preimage,e.apply_symm_apply] using hy
      rw [ht]
      exact hc.image hi
    refine Units.isEmbedding_val₀.isInducing.isCompact_preimage' hk fun x hx => ?_
    have h : 1 ≤ ‖e x‖ := hx.1
    exact ⟨Units.mk0 x (by intro h0; norm_num [h0] at h),rfl⟩
  · let : NeZero d := ⟨hd.ne'⟩
    have hf : Set.Finite (rootsOfUnity d F : Set Fˣ) :=
      Set.finite_coe_iff.mp (inferInstance : Finite (rootsOfUnity d F))
    exact hf.subset fun x hx => (mem_rootsOfUnity _ _).mpr (MonoidHom.mem_ker.mp hx)

end KPArchRadial.ComplexPlace

/-- Power pushforwards at split positive real and complex places. -/
def KPTraceArchPowerMeasureStatement : Prop :=
  (∀ [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] (μ : Measure ℝ≥0ˣ) [μ.IsHaarMeasure]
    (d : ℕ), 0 < d → μ.map (fun x => x ^ d) = (d : ℝ≥0)⁻¹ • μ) ∧
  (∀ {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] (v : InfinitePlace K)
    [MeasurableSpace v.Completionˣ] [BorelSpace v.Completionˣ] (μ : Measure v.Completionˣ)
    [μ.IsHaarMeasure] (d : ℕ), 0 < d → μ.map (fun x => x ^ d) = (d : ℝ≥0)⁻¹ • μ)

theorem kpTraceArchPowerMeasure : KPTraceArchPowerMeasureStatement := by
  refine ⟨@kpTrace_positive_map_pow,?_⟩
  intro K _ _ _ v m hb μ hμ d hd
  exact @KPArchRadial.ComplexPlace.completion_map_pow K _ _ _ v m hb μ hμ d hd

end Langlands.KazhdanPatterson
