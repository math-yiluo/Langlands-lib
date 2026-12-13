import Langlands.Analysis.CompactOrbitReproduction
import Langlands.Analysis.CompactSubgroupDoubleAverage
import Langlands.Analysis.SphericalIntegratedAction
import Mathlib.Topology.UrysohnsLemma

/-! # Spherical bounds on coefficients

The integrated spherical estimate bounds the compact double average of the
absolute value of a coefficient. Compact orbit reproduction then bounds the
coefficient itself for vectors of finite-dimensional compact orbit span. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped CompactlySupported ComplexConjugate InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {K : Subgroup G} [CompactSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (μ : Measure G) {ν : Measure K} (π : G →* (E →L[ℂ] E))
  (hπnorm : ∀ (g : G) (v : E), ‖π g v‖ = ‖v‖)
  (hπcont : ∀ v : E, Continuous (fun g => π g v))

/-- Pointwise spherical domination of a coefficient for two vectors of finite-dimensional compact
orbit span, given all diagonal \(L^p\) bounds for the second inner product entry. -/
def SphericalCoefficientBoundStatement
    [IsFiniteMeasureOnCompacts μ] [SigmaFinite μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] [μ.IsInvInvariant] [μ.IsOpenPosMeasure]
    (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    [ν.IsMulRightInvariant] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] (φ : G → ℝ) : Prop :=
  have := ‹CompleteSpace E›;
  have := ‹CompactSpace K›;
  have := ‹BorelSpace G›;
  have := ‹SecondCountableTopology G›;
  have := ‹LocallyCompactSpace G›;
  have := ‹T2Space G›;
  have := ‹IsTopologicalGroup G›;
  (∀ (g : G) (v : E), ‖π g v‖ = ‖v‖) → (∀ v : E, Continuous (fun g => π g v)) →
  Continuous φ → HasSphericalProduct ν φ → (∀ x, 0 < φ x) →
  (∀ x, φ x⁻¹ = φ x) → (∀ (k : K) x, φ ((k : G) * x) = φ x) →
  (∀ (k : K) x, φ (x * (k : G)) = φ x) →
  ∀ v w : E,
    (∀ p : ℝ, 2 < p → MemLp (fun x => inner ℂ v (π x v)) (ENNReal.ofReal p) μ) →
    FiniteDimensional ℂ (Submodule.span ℂ (range fun k : K => π (k : G) v)) →
    FiniteDimensional ℂ (Submodule.span ℂ (range fun k : K => π (k : G) w)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖inner ℂ w (π x v)‖ ≤ C * φ x

variable [IsFiniteMeasureOnCompacts μ] [SigmaFinite μ] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] [μ.IsInvInvariant] [μ.IsOpenPosMeasure]
  [IsProbabilityMeasure ν] {φ : G → ℝ}

include hπnorm hπcont

omit [T2Space G] in
private theorem integral_mul_norm_coefficient_le
    (hφ : Continuous φ) (hprod : HasSphericalProduct ν φ)
    (hpos : ∀ x, 0 < φ x) (hinv : ∀ x, φ x⁻¹ = φ x)
    (H : C_c(G, ℝ)) (hH : ∀ x, 0 ≤ H x)
    (hleft : ∀ (k : K) x, H ((k : G) * x) = H x)
    (hright : ∀ (k : K) x, H (x * (k : G)) = H x)
    (v w : E) (hv : ∀ p : ℝ, 2 < p → MemLp (fun x => inner ℂ v (π x v)) (ENNReal.ofReal p) μ) :
    (∫ x, H x * ‖inner ℂ w (π x v)‖ ∂μ) ≤ (∫ x, H x * φ x ∂μ) * ‖v‖ * ‖w‖ := by
  let a : G → ℂ := fun x => inner ℂ w (π x v)
  have ha : Continuous a := (innerSL ℂ w).continuous.comp (hπcont v)
  let c : ℝ := (∫ x, H x * φ x ∂μ) * ‖v‖ * ‖w‖
  have hδ (δ : ℝ) (hδpos : 0 < δ) :
      (∫ x, H x * ‖a x‖ ∂μ) ≤ c + δ * ∫ x, H x ∂μ := by
    have hd (x : G) : 0 < δ + ‖a x‖ := add_pos_of_pos_of_nonneg hδpos (norm_nonneg _)
    let b : G → ℝ := fun x => H x * (‖a x‖ ^ 2 / (δ + ‖a x‖))
    have hb : Continuous b :=
      H.continuous.mul ((ha.norm.pow 2).div (continuous_const.add ha.norm) (fun x => (hd x).ne'))
    let F : C_c(G, ℂ) :=
      { toFun := fun x => (H x : ℂ) * (conj (a x) / ((δ + ‖a x‖ : ℝ) : ℂ))
        continuous_toFun := (Complex.continuous_ofReal.comp H.continuous).mul
          ((Complex.continuous_conj.comp ha).div
            (Complex.continuous_ofReal.comp (continuous_const.add ha.norm))
            (fun x => Complex.ofReal_ne_zero.mpr (hd x).ne'))
        hasCompactSupport' :=
          (H.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right }
    have hF (x : G) : ‖F x‖ ≤ H x := by
      change ‖(H x : ℂ) * (conj (a x) / ((δ + ‖a x‖ : ℝ) : ℂ))‖ ≤ H x
      rw [norm_mul, norm_div, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hH x), Real.norm_of_nonneg (hd x).le]
      exact mul_le_of_le_one_right (hH x) ((div_le_one (hd x)).mpr (le_add_of_nonneg_left hδpos.le))
    have hfprod (x : G) : F x * a x = (b x : ℂ) := by
      change (H x : ℂ) * (conj (a x) / ((δ + ‖a x‖ : ℝ) : ℂ)) * a x = _
      rw [mul_assoc, div_mul_eq_mul_div, Complex.conj_mul']
      push_cast [b]
      rfl
    have hbint : Integrable b μ := hb.integrable_of_hasCompactSupport H.hasCompactSupport.mul_right
    have htest := norm_compactlySupportedIntegratedAction_le_spherical μ π hπnorm hπcont
      hφ hprod hpos hinv F H hF hleft hright v hv
    have hpair := inner_compactlySupportedIntegratedAction μ π hπnorm hπcont F w v
    have hbi : (∫ x, b x ∂μ) ≤ c := by
      calc
        _ ≤ ‖((∫ x, b x ∂μ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact le_abs_self _
        _ = ‖inner ℂ w (compactlySupportedIntegratedAction μ π hπnorm hπcont F v)‖ := by
          rw [hpair, ← integral_complex_ofReal]
          exact congrArg norm (integral_congr_ae (ae_of_all _ fun x => (hfprod x).symm))
        _ ≤ ‖w‖ * ‖compactlySupportedIntegratedAction μ π hπnorm hπcont F v‖ :=
          norm_inner_le_norm _ _
        _ ≤ c := by
          rw [mul_comm ‖w‖]
          exact mul_le_mul_of_nonneg_right htest (norm_nonneg _)
    have hgap (x : G) : H x * ‖a x‖ ≤ b x + δ * H x := by
      have h : ‖a x‖ - δ ≤ ‖a x‖ ^ 2 / (δ + ‖a x‖) := by
        apply (le_div_iff₀ (hd x)).mpr
        nlinarith [sq_nonneg δ]
      calc
        _ ≤ H x * (‖a x‖ ^ 2 / (δ + ‖a x‖) + δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (hH x)
        _ = _ := by dsimp [b]; ring
    have hai := (H.continuous.mul ha.norm).integrable_of_hasCompactSupport
      H.hasCompactSupport.mul_right (μ := μ)
    have hHi : Integrable (fun x => H x) μ :=
      H.continuous.integrable_of_hasCompactSupport H.hasCompactSupport
    have hδi : Integrable (fun x => δ * H x) μ := hHi.const_mul δ
    calc
      _ ≤ ∫ x, b x + δ * H x ∂μ := integral_mono hai (hbint.add hδi) hgap
      _ = (∫ x, b x ∂μ) + δ * ∫ x, H x ∂μ := by
        simpa only [integral_const_mul] using integral_add hbint hδi
      _ ≤ _ := add_le_add hbi le_rfl
  have hcont : Continuous fun δ : ℝ => c + δ * ∫ x, H x ∂μ := by fun_prop
  have hlim : Tendsto (fun δ : ℝ => c + δ * ∫ x, H x ∂μ) (𝓝[Set.Ioi 0] 0) (𝓝 c) := by
    simpa only [ContinuousWithinAt, zero_mul, add_zero] using
      hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  apply ge_of_tendsto hlim
  have hposδ : ∀ᶠ δ : ℝ in 𝓝[Set.Ioi 0] 0, 0 < δ := self_mem_nhdsWithin
  exact hposδ.mono hδ

variable [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsInvInvariant]

omit [T2Space G] in
/-- A positive, continuous, symmetric spherical weight bounds the compact average of the
absolute value of the coefficient at each point. -/
theorem compactSubgroupDoubleAverage_norm_coefficient_le_spherical
    (hφ : Continuous φ) (hprod : HasSphericalProduct ν φ)
    (hpos : ∀ x, 0 < φ x) (hinv : ∀ x, φ x⁻¹ = φ x)
    (hφleft : ∀ (k : K) x, φ ((k : G) * x) = φ x)
    (hφright : ∀ (k : K) x, φ (x * (k : G)) = φ x)
    (v w : E) (hv : ∀ p : ℝ, 2 < p → MemLp (fun x => inner ℂ v (π x v)) (ENNReal.ofReal p) μ)
    (x : G) :
    compactSubgroupDoubleAverage ν (fun g => ‖inner ℂ w (π g v)‖) x ≤ φ x * ‖v‖ * ‖w‖ := by
  let a : G → ℝ := fun g => ‖inner ℂ w (π g v)‖
  have ha : Continuous a := ((innerSL ℂ w).continuous.comp (hπcont v)).norm
  let U := compactSubgroupDoubleAverage ν a
  have hU : Continuous U := continuous_compactSubgroupDoubleAverage ν ha
  let D : G → ℝ := fun g => U g - φ g * ‖v‖ * ‖w‖
  have hD : Continuous D := hU.sub ((hφ.mul continuous_const).mul continuous_const)
  change U x ≤ φ x * ‖v‖ * ‖w‖
  by_contra! h
  have hx : x ∈ {g | 0 < D g} := sub_pos.mpr h
  obtain ⟨η, hηx, hηc, hηs, hηn⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_singleton (x := x)) (isOpen_lt continuous_const hD) (singleton_subset_iff.mpr hx)
  let ηc : C_c(G, ℝ) := ⟨η, hηc⟩
  have hηone : ηc x = 1 := hηx (mem_singleton x)
  let H : C_c(G, ℝ) :=
    ⟨⟨compactSubgroupDoubleAverage ν ηc, continuous_compactSubgroupDoubleAverage ν ηc.continuous⟩,
      hasCompactSupport_compactSubgroupDoubleAverage ν ηc.hasCompactSupport⟩
  have hH (g : G) : 0 ≤ H g := integral_nonneg (fun z => (hηn _).1)
  have htest := integral_mul_norm_coefficient_le μ π hπnorm hπcont hφ hprod hpos hinv H hH
    (compactSubgroupDoubleAverage_mul_left ν ηc) (compactSubgroupDoubleAverage_mul_right ν ηc)
    v w hv
  have hHleft : (∫ g, H g * a g ∂μ) = ∫ g, ηc g * U g ∂μ :=
    integral_compactSubgroupDoubleAverage_mul ν μ ηc ha
  have hHright : (∫ g, H g * φ g ∂μ) = ∫ g, ηc g * φ g ∂μ := by
    rw [show (∫ g, H g * φ g ∂μ) = ∫ g, ηc g * compactSubgroupDoubleAverage ν φ g ∂μ from
      integral_compactSubgroupDoubleAverage_mul ν μ ηc hφ]
    apply integral_congr_ae (ae_of_all _ fun g => ?_)
    congr 1
    simp only [compactSubgroupDoubleAverage, hφleft, hφright, integral_const, probReal_univ, one_smul]
  have hInt : (∫ g, ηc g * D g ∂μ) ≤ 0 := by
    have hηU : Integrable (fun g => ηc g * U g) μ :=
      (ηc.continuous.mul hU).integrable_of_hasCompactSupport ηc.hasCompactSupport.mul_right
    have hηφ : Integrable (fun g => ηc g * φ g) μ :=
      (ηc.continuous.mul hφ).integrable_of_hasCompactSupport ηc.hasCompactSupport.mul_right
    have hηφvw : Integrable (fun g => ηc g * φ g * ‖v‖ * ‖w‖) μ :=
      (hηφ.mul_const _).mul_const _
    change (∫ g, H g * a g ∂μ) ≤ _ at htest
    rw [hHleft, hHright] at htest
    calc
      _ = ∫ g, ηc g * U g - ηc g * φ g * ‖v‖ * ‖w‖ ∂μ := by
        simp only [D, mul_sub, ← mul_assoc]
      _ = (∫ g, ηc g * U g ∂μ) - (∫ g, ηc g * φ g ∂μ) * ‖v‖ * ‖w‖ := by
        rw [integral_sub hηU hηφvw, integral_mul_const, integral_mul_const]
      _ ≤ 0 := sub_nonpos.mpr htest
  have hstrict : 0 < ∫ g, ηc g * D g ∂μ := by
    refine (ηc.continuous.mul hD).integral_pos_of_hasCompactSupport_nonneg_nonzero
      ηc.hasCompactSupport.mul_right (fun g => ?_) (x := x) ?_
    · by_cases hg : ηc g = 0
      · simp [hg]
      · exact mul_nonneg (hηn g).1 (le_of_lt (hηs (subset_tsupport _ hg)))
    · rw [hηone, one_mul]
      exact (sub_pos.mpr h).ne'
  exact hstrict.not_ge hInt

omit [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] in
private theorem norm_coefficient_le_compactSubgroupDoubleAverage [ν.IsOpenPosMeasure]
    (v w : E)
    (hV : FiniteDimensional ℂ (Submodule.span ℂ (range fun k : K => π (k : G) v)))
    (hW : FiniteDimensional ℂ (Submodule.span ℂ (range fun k : K => π (k : G) w))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x,
      ‖inner ℂ w (π x v)‖ ≤
        M * compactSubgroupDoubleAverage ν (fun g => ‖inner ℂ w (π g v)‖) x := by
  let F (u : E) : C(K, E) := ⟨fun k => π (k : G) u, (hπcont u).comp continuous_subtype_val⟩
  obtain ⟨a, ha⟩ := compactOrbitReproduction ν (F v) hV (1 : K)
  obtain ⟨b, hb⟩ := compactOrbitReproduction ν (F w) hW (1 : K)
  have hav : (∫ k : K, a k • π (k : G) v ∂ν) = v := by
    change (∫ k : K, a k • π (k : G) v ∂ν) = π (1 : G) v at ha
    simpa only [map_one, one_apply_eq_self] using ha
  have hbw : (∫ k : K, b k • π (k : G) w ∂ν) = w := by
    change (∫ k : K, b k • π (k : G) w ∂ν) = π (1 : G) w at hb
    simpa only [map_one, one_apply_eq_self] using hb
  have haInt : Integrable (fun k : K => a k • π (k : G) v) ν :=
    CompactAverage.integrable_of_continuous ν (a.continuous.smul (F v).continuous)
  have hbInt : Integrable (fun k : K => b k • π (k : G) w) ν :=
    CompactAverage.integrable_of_continuous ν (b.continuous.smul (F w).continuous)
  refine ⟨‖a‖ * ‖b‖, mul_nonneg (norm_nonneg _) (norm_nonneg _), fun x => ?_⟩
  have hfirst : inner ℂ w (π x v) =
      ∫ k : K, conj (b k) * inner ℂ (π (k : G) w) (π x v) ∂ν := by
    calc
      _ = conj (inner ℂ (π x v) w) := (inner_conj_symm _ _).symm
      _ = conj (∫ k : K, inner ℂ (π x v) (b k • π (k : G) w) ∂ν) := by
        rw [integral_inner hbInt, hbw]
      _ = _ := by
        rw [← integral_conj]
        apply integral_congr_ae (ae_of_all _ fun k => ?_)
        rw [inner_smul_right, map_mul, inner_conj_symm]
  have hsecond (k : K) : inner ℂ (π (k : G) w) (π x v) =
      ∫ l : K, a l * inner ℂ (π (k : G) w) (π (x * (l : G)) v) ∂ν := by
    have h := ((innerSL ℂ (π (k : G) w)).comp (π x)).integral_comp_comm haInt
    rw [hav] at h
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul,
      inner_smul_right, smul_eq_mul, map_mul, mul_apply_eq_comp] using h.symm
  have hinner (g y : G) : inner ℂ (π g w) (π y v) = inner ℂ w (π (g⁻¹ * y) v) := by
    have hg := (LinearMap.norm_map_iff_inner_map_map (π g)).mp (hπnorm g) w (π (g⁻¹ * y) v)
    have hcancel : π g (π (g⁻¹ * y) v) = π y v := by
      change (π g * π (g⁻¹ * y)) v = π y v
      rw [← map_mul, mul_inv_cancel_left]
    simpa only [hcancel] using hg
  let A : K × K → G := fun z => (z.1 : G)⁻¹ * x * (z.2 : G)
  have hA : Continuous A := by dsimp only [A]; fun_prop
  let q : G → ℂ := fun y => inner ℂ w (π y v)
  have hq : Continuous q := (innerSL ℂ w).continuous.comp (hπcont v)
  let B : K × K → ℂ := fun z => conj (b z.1) * a z.2 * q (A z)
  have hB : Continuous B :=
    (((Complex.continuous_conj.comp b.continuous).comp continuous_fst).mul
      (a.continuous.comp continuous_snd)).mul (hq.comp hA)
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  have hBi : Integrable B (ν.prod ν) :=
    integrableOn_univ.mp (hB.continuousOn.integrableOn_compact isCompact_univ)
  have hcoef : q x = ∫ z, B z ∂ν.prod ν := by
    change inner ℂ w (π x v) = _
    rw [hfirst, integral_prod B hBi]
    apply integral_congr_ae (ae_of_all _ fun k => ?_)
    rw [hsecond, ← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun l => ?_)
    simp only [B, q, A, hinner, mul_assoc]
  have hinv : MeasurePreserving ((MeasurableEquiv.inv K).prodCongr (MeasurableEquiv.refl K))
      (ν.prod ν) (ν.prod ν) := (Measure.measurePreserving_inv ν).prod (MeasurePreserving.id ν)
  have hdom (z : K × K) : ‖B z‖ ≤ (‖a‖ * ‖b‖) * ‖q (A z)‖ := by
    dsimp only [B]
    rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm ‖b z.1‖]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (a.norm_coe_le_norm _) (b.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)
  have hdomc : Continuous (fun z : K × K => (‖a‖ * ‖b‖) * ‖q (A z)‖) :=
    continuous_const.mul (hq.comp hA).norm
  have hdomi : Integrable (fun z : K × K => (‖a‖ * ‖b‖) * ‖q (A z)‖) (ν.prod ν) :=
    integrableOn_univ.mp (hdomc.continuousOn.integrableOn_compact isCompact_univ)
  calc
    ‖q x‖ = ‖∫ z, B z ∂ν.prod ν‖ := congrArg norm hcoef
    _ ≤ ∫ z, ‖B z‖ ∂ν.prod ν := norm_integral_le_integral_norm B
    _ ≤ ∫ z, (‖a‖ * ‖b‖) * ‖q (A z)‖ ∂ν.prod ν := integral_mono hBi.norm hdomi hdom
    _ = (‖a‖ * ‖b‖) * compactSubgroupDoubleAverage ν (fun g => ‖q g‖) x := by
      rw [integral_const_mul, compactSubgroupDoubleAverage]
      congr 1
      exact hinv.integral_comp' (fun z : K × K => ‖q ((z.1 : G) * x * (z.2 : G))‖)

omit hπnorm hπcont in
theorem sphericalCoefficientBound [ν.IsOpenPosMeasure] :
    SphericalCoefficientBoundStatement μ π ν φ := by
  intro hπnorm hπcont hφ hprod hpos hinv hφleft hφright v w hv hV hW
  obtain ⟨M, hM, hbound⟩ :=
    norm_coefficient_le_compactSubgroupDoubleAverage (ν := ν) π hπnorm hπcont v w hV hW
  refine ⟨M * ‖v‖ * ‖w‖, mul_nonneg (mul_nonneg hM (norm_nonneg _)) (norm_nonneg _), fun x => ?_⟩
  calc
    _ ≤ M * compactSubgroupDoubleAverage ν (fun g => ‖inner ℂ w (π g v)‖) x := hbound x
    _ ≤ M * (φ x * ‖v‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left
        (compactSubgroupDoubleAverage_norm_coefficient_le_spherical μ π hπnorm hπcont
          hφ hprod hpos hinv hφleft hφright v w hv x) hM
    _ = _ := by ring

omit hπnorm hπcont in
theorem sphericalCoefficientBound_explicit
    (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    [ν.IsMulRightInvariant] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] (φ : G → ℝ) :
    SphericalCoefficientBoundStatement μ π ν φ :=
  sphericalCoefficientBound μ π

end Langlands.Analysis
