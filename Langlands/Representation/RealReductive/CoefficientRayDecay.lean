import Langlands.Representation.RealReductive.CoefficientPowerAverages
import Langlands.Representation.RealReductive.NilradicalConjugationHaar
import Langlands.Representation.RealReductive.ParabolicInducingSlice
import Langlands.Representation.RealReductive.ZeroReductiveProjection
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive

/-! # Weighted pointwise decay along rays -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Langlands.Analysis Topology Filter

universe u v

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

/-- The split exponential projected to the zero group along the central split component. -/
def projectedSplitExp (P : ParabolicPair R) (hR : R.IsInnerType) (H : P.splitPart) : R.zeroGroup :=
  R.zeroProjection hR (P.splitPartExp H : G)

lemma rho_pos_of_noncentral_chamber {H : P.splitPart} (hH : H ∈ P.closedPositiveChamber)
    (hne : ∃ α ∈ P.positiveRoots, 0 < α H) : 0 < P.rho H := by
  obtain ⟨α, hα, ha⟩ := hne
  have hnt : Nontrivial (P.rootSpace α) := Submodule.nontrivial_iff_ne_bot.mpr hα.1.2
  have hdim := (Module.finrank_pos_iff (R := ℝ) (M := P.rootSpace α)).mpr hnt
  rw [P.rho_apply]
  refine mul_pos (by norm_num) (Finset.sum_pos' (fun β hβ => mul_nonneg (by positivity)
    (hH β (P.positiveRoots_finite.mem_toFinset.mp hβ))) ?_)
  exact ⟨α, P.positiveRoots_finite.mem_toFinset.mpr hα, mul_pos (by exact_mod_cast hdim) ha⟩

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

/-- Uniform volume control on the zero group from the expanding nilradical. -/
theorem exists_projectedSplitExp_overlap_bound (P : ParabolicPair R) (hR : R.IsInnerType)
    (C : Set R.zeroGroup) (hC : IsCompact C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ H z, Real.exp (2 * P.rho H) *
      μ.real (haarConjugationOverlap C (P.projectedSplitExp hR H) z) ≤ B := by
  have := R.locallyCompactSpace
  have := R.secondCountableTopology
  have := R.t2Space
  have := R.isMulRightInvariant_zeroGroup_haar hR μ
  have := R.secondCountableTopology_zeroGroup
  have : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  have : LocallyCompactSpace P.nilradicalSubgroup :=
    P.isClosed_nilradicalSubgroup.locallyCompactSpace
  let : MeasurableSpace P.nilradicalSubgroup := borel _
  have : BorelSpace P.nilradicalSubgroup := ⟨rfl⟩
  let ν : Measure P.nilradicalSubgroup := Measure.haar
  have : ν.IsHaarMeasure := by unfold ν; infer_instance
  let j := Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup
  have hj : IsClosedEmbedding j := by
    refine ⟨(IsEmbedding.of_comp_iff (g := fun g : R.zeroGroup => (g : G))
      IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal, ?_⟩
    have he : range j = (fun g : R.zeroGroup => (g : G)) ⁻¹' (P.nilradicalSubgroup : Set G) := by
      ext g
      constructor
      · rintro ⟨n, rfl⟩
        exact n.2
      · exact fun hg => ⟨⟨g, hg⟩, rfl⟩
    rw [he]
    exact P.isClosed_nilradicalSubgroup.preimage continuous_subtype_val
  obtain ⟨B, hB, h⟩ := exists_haar_conjugation_overlap_bound μ ν j hj hC
  refine ⟨B, hB, fun H z => ?_⟩
  have he (n : P.nilradicalSubgroup) : R.zeroProjection hR (n : G) = j n :=
    R.zeroProjection_zeroGroup hR (j n)
  have hc (n : P.nilradicalSubgroup) : j (P.nilradicalConj (P.splitPartExp H) n) =
      P.projectedSplitExp hR H * j n * (P.projectedSplitExp hR H)⁻¹ := by
    rw [← he, ← he n, coe_nilradicalConj, map_mul, map_mul, map_inv]
    rfl
  have hb := h (P.projectedSplitExp hR H) z (P.nilradicalConj (P.splitPartExp H))
    (Real.exp (-(2 * P.rho H))) (Real.exp_pos _).le hc
    (fun f => P.integral_nilradicalConj_splitPartExp ν H f)
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Weighted pointwise decay for an integrable coefficient on the zero group. -/
theorem tendsto_weighted_coefficientNormPower (hR : R.IsInnerType) (hP : P.IsMinimal)
    {f : G → ℂ} (hf : Continuous f) (hz : IsEnvelopingCenterFiniteFunction R f)
    (hK : IsKBifiniteFunction R f) {p : ℝ} (hp : 1 ≤ p)
    (hm : MemLp (fun g : R.zeroGroup => f (g : G)) (ENNReal.ofReal p) μ)
    {H : P.splitPart} (hρ : 0 < P.rho H) (k l : R.zeroGroup) :
    Tendsto (fun t : ℝ => Real.exp (2 * P.rho (t • H)) *
      coefficientNormPower R f p (k * P.projectedSplitExp hR (t • H) * l)) atTop (𝓝 0) := by
  have := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have := R.isMulRightInvariant_zeroGroup_haar hR μ
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hi : Integrable (coefficientNormPower R f p) μ := by
    have h := hm.integrable_norm_rpow (by simp [hp0]) (by simp)
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact h
  obtain ⟨C, hC, h1⟩ := exists_compact_mem_nhds (1 : R.zeroGroup)
  obtain ⟨B, -, hb⟩ := exists_coefficient_haarDoubleIntegral_bound μ hR hP hf hz hK hp hC h1
  let w (t : ℝ) := Real.exp (2 * P.rho (t • H))
  let a (t : ℝ) := P.projectedSplitExp hR (t • H)
  have hw : Tendsto w atTop atTop := by
    apply Real.tendsto_exp_atTop.comp
    simp only [map_smul, smul_eq_mul]
    exact (tendsto_id.atTop_mul_const hρ).const_mul_atTop (by norm_num)
  have hc : 0 < μ.real C := ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds h1).ne'
    hC.measure_lt_top.ne
  have ht := tendsto_haarDoubleIntegral_of_overlap μ (a := a) (fun _ => (Real.exp_pos _).le) hw
    (fun D hD => by
      obtain ⟨A, hA, ha⟩ := P.exists_projectedSplitExp_overlap_bound μ hR D hD
      exact ⟨A, hA, fun t => ha (t • H)⟩) hC hc hi k l
  have hlim := ht.const_mul B
  rw [mul_zero] at hlim
  refine squeeze_zero (fun t => mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg (norm_nonneg _) _)) (fun t => ?_) hlim
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le

/-- The unitary split-central character transports the limit to every affine ray
with positive `ρ`-slope, with arbitrary fixed multipliers in the full group. -/
theorem tendsto_exp_mul_norm_coefficient (hR : R.IsInnerType) (hP : P.IsMinimal)
    {f : G → ℂ} (hf : Continuous f) (hz : IsEnvelopingCenterFiniteFunction R f)
    (hK : IsKBifiniteFunction R f) {p : ℝ} (hp : 1 ≤ p)
    (hm : MemLp (fun g : R.zeroGroup => f (g : G)) (ENNReal.ofReal p) μ)
    (hχ : ∃ χ : R.splitComponent →* ℂˣ, Continuous χ ∧ (∀ a, ‖(χ a : ℂ)‖ = 1) ∧
      ∀ (a : R.splitComponent) (g : G), f ((a : G) * g) = (χ a : ℂ) * f g)
    {H : P.splitPart} (hρ : 0 < P.rho H) (k l : G) (X : P.splitPart) :
    Tendsto (fun t : ℝ => Real.exp ((2 / p * P.rho H) * t) *
      ‖f (k * (P.splitPartExp (X + t • H) : G) * l)‖) atTop (𝓝 0) := by
  obtain ⟨χ, -, hunit, htrans⟩ := hχ
  have he (g : G) : ‖f g‖ = ‖f (R.zeroProjection hR g : G)‖ := by
    conv_lhs => rw [← R.splitProjection_mul_zeroProjection hR g, htrans, norm_mul, hunit, one_mul]
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have ht := tendsto_weighted_coefficientNormPower μ hR hP hf hz hK hp hm hρ
    (R.zeroProjection hR (k * (P.splitPartExp X : G))) (R.zeroProjection hR l)
  have hlim := (Real.continuous_rpow_const (inv_nonneg.mpr hp0.le)).continuousAt.tendsto.comp ht
  rw [Real.zero_rpow (inv_pos.mpr hp0).ne'] at hlim
  apply hlim.congr'
  refine Eventually.of_forall fun t => ?_
  simp only [Function.comp_apply, coefficientNormPower, projectedSplitExp, map_smul, smul_eq_mul]
  rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _),
    Real.rpow_rpow_inv (norm_nonneg _) hp0.ne', ← Real.exp_mul,
    show 2 * (t * P.rho H) * p⁻¹ = 2 / p * P.rho H * t by ring,
    he (k * _ * l), P.splitPartExp_add]
  simp only [Subgroup.coe_mul, map_mul, mul_assoc]

end Langlands.RealReductive.ParabolicPair
