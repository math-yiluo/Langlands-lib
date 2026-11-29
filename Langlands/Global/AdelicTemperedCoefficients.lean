import Langlands.Global.AdelicTemperedWeightedAction
import Langlands.Global.RationalQuotientUnfolding
import Langlands.Representation.Unitary.WeightedTranslationPointwise
import Langlands.Analysis.LocalConvolutionContinuity

/-! # Continuous representatives of smoothed weighted functions on `[G]`

For `F ∈ L²([G])` and the weighted right action `π_m`, a *height representative* of `F` is a
continuous left `G(F)`-invariant function `c` on `G(𝔸)` with `σ_{[G]}^{-m} · c(y.out) = F(y)` for
almost every `y`. Height representatives are unique, additive, compatible with `π_m`, and every
smoothed vector `∫ φ(g) π_m(g) F dg` has one, whose value at `1` is bounded by a multiple of
`‖F‖`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global

open AdelicGroupPoints Langlands.GroupScheme

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Q" => RationalQuotient F G
local notation "Γ" => rationalSubgroup F G
local notation "μQ" => rationalQuotientHaarMeasure F G

variable {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (m : ℕ)

/-- `c` is a continuous, left `G(F)`-invariant function with `σ_{[G]}^{-m} c(y.out) = F(y)` for
almost every `y ∈ [G]`. -/
def IsHeightRepresentative (Fv : Lp ℂ 2 μQ) (c : AdelicGroupPoints F G → ℂ) : Prop :=
  Continuous c ∧ (∀ q ∈ Γ, ∀ x, c (q * x) = c x) ∧
    (Fv : Q → ℂ) =ᵐ[μQ] fun y => heightInverse rho m y * c y.out

/-- A continuous left `G(F)`-invariant function vanishing almost everywhere on `[G]` vanishes. -/
theorem eq_zero_of_out_ae_eq_zero {d : AdelicGroupPoints F G → ℂ} (hd : Continuous d)
    (hinv : ∀ q ∈ Γ, ∀ x, d (q * x) = d x) (hae : (fun y : Q => d y.out) =ᵐ[μQ] 0) :
    d = 0 := by
  by_contra hne
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, d x₀ ≠ 0 := by
    by_contra h
    exact hne (funext fun x => by simpa using (not_exists.mp h x))
  set U := {x | d x ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_ne_fun hd continuous_const
  set V := LeftCosetSpace.mk Γ '' U with hVdef
  have hV : IsOpen V := (LeftCosetSpace.isOpenQuotientMap_mk Γ).isOpenMap U hU
  have hVsub : V ⊆ {y : Q | ¬ d y.out = (0 : Q → ℂ) y} := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, hq, hout⟩ := out_mk_eq_rational_mul (F := F) (G := G) x
    change ¬ d (LeftCosetSpace.mk Γ x).out = 0
    rw [hout, hinv q hq]
    exact hx
  have hV0 : μQ V = 0 := measure_mono_null hVsub (ae_iff.mp hae)
  have hs := LeftCosetSpace.isFundamentalDomain Γ (isDiscrete_rationalSubgroup F G)
    (Measure.haar : Measure (AdelicGroupPoints F G))
  rw [rationalQuotientHaarMeasure_eq F G hs,
    LeftCosetSpace.quotientMeasure_apply _ _ _ hV.measurableSet] at hV0
  have hinvV : ∀ r : Γ, r • (LeftCosetSpace.mk Γ ⁻¹' V) = LeftCosetSpace.mk Γ ⁻¹' V := by
    intro r
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [Set.mem_preimage]
    rw [Subgroup.smul_def, smul_eq_mul, LeftCosetSpace.mk_subgroup_mul]
  have hpre := hs.measure_zero_of_invariant (LeftCosetSpace.mk Γ ⁻¹' V) hinvV hV0
  have hpos : 0 < (Measure.haar : Measure (AdelicGroupPoints F G))
      (LeftCosetSpace.mk Γ ⁻¹' V) :=
    (hV.preimage (LeftCosetSpace.continuous_mk Γ)).measure_pos _ ⟨x₀, ⟨x₀, hx₀, rfl⟩⟩
  exact hpos.ne' hpre

variable {rho m}

theorem IsHeightRepresentative.unique {Fv : Lp ℂ 2 μQ} {c c' : AdelicGroupPoints F G → ℂ}
    (h : IsHeightRepresentative rho m Fv c) (h' : IsHeightRepresentative rho m Fv c') :
    c = c' := by
  have hd : c - c' = 0 := by
    refine eq_zero_of_out_ae_eq_zero (h.1.sub h'.1) (fun q hq x => ?_) ?_
    · simp only [Pi.sub_apply, h.2.1 q hq x, h'.2.1 q hq x]
    · filter_upwards [h.2.2, h'.2.2] with y h1 h2
      rw [h1] at h2
      have hne : heightInverse rho m y ≠ 0 := by
        unfold heightInverse
        exact_mod_cast (inv_pos.mpr (heightPower_pos rho m y)).ne'
      have := mul_left_cancel₀ hne h2
      simp only [Pi.sub_apply, Pi.zero_apply, this, sub_self]
  exact sub_eq_zero.mp hd

theorem IsHeightRepresentative.add {Fv Fv' : Lp ℂ 2 μQ} {c c' : AdelicGroupPoints F G → ℂ}
    (h : IsHeightRepresentative rho m Fv c) (h' : IsHeightRepresentative rho m Fv' c') :
    IsHeightRepresentative rho m (Fv + Fv') (c + c') := by
  refine ⟨h.1.add h'.1, fun q hq x => by simp only [Pi.add_apply, h.2.1 q hq x, h'.2.1 q hq x],
    ?_⟩
  filter_upwards [Lp.coeFn_add Fv Fv', h.2.2, h'.2.2] with y h0 h1 h2
  rw [h0, Pi.add_apply, h1, h2, Pi.add_apply, mul_add]

theorem IsHeightRepresentative.smul (a : ℂ) {Fv : Lp ℂ 2 μQ} {c : AdelicGroupPoints F G → ℂ}
    (h : IsHeightRepresentative rho m Fv c) :
    IsHeightRepresentative rho m (a • Fv) (a • c) := by
  refine ⟨h.1.const_smul a, fun q hq x => by simp only [Pi.smul_apply, h.2.1 q hq x], ?_⟩
  filter_upwards [Lp.coeFn_smul a Fv, h.2.2] with y h0 h1
  rw [h0, Pi.smul_apply, h1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem IsHeightRepresentative.zero : IsHeightRepresentative rho m 0 0 := by
  refine ⟨continuous_const, fun q hq x => rfl, ?_⟩
  filter_upwards [Lp.coeFn_zero ℂ 2 μQ] with y hy
  rw [hy]
  simp

theorem IsHeightRepresentative.sum {α : Type*} (s : Finset α) (Fv : α → Lp ℂ 2 μQ)
    (c : α → AdelicGroupPoints F G → ℂ) (h : ∀ i ∈ s, IsHeightRepresentative rho m (Fv i) (c i)) :
    IsHeightRepresentative rho m (∑ i ∈ s, Fv i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsHeightRepresentative.zero (rho := rho) (m := m))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsHeightRepresentative.translate (hG : IsConnectedReductive G) (g : AdelicGroupPoints F G)
    {Fv : Lp ℂ 2 μQ} {c : AdelicGroupPoints F G → ℂ} (h : IsHeightRepresentative rho m Fv c) :
    IsHeightRepresentative rho m (weightedRightAction rho m hG g Fv) (fun x => c (x * g)) := by
  refine ⟨h.1.comp (continuous_id.mul continuous_const), fun q hq x => by
    simp only; rw [mul_assoc, h.2.1 q hq], ?_⟩
  have hqmp := (measurePreserving_rightTranslate_of_reductive hG g).quasiMeasurePreserving
  filter_upwards [coeFn_weightedRightOperator rho m hG g Fv, hqmp.ae_eq_comp h.2.2] with y h1 h2
  simp only [Function.comp_apply] at h2
  rw [weightedRightAction_apply, h1, h2]
  obtain ⟨q, hq, hout⟩ := out_mk_eq_rational_mul (F := F) (G := G) (y.out * g)
  rw [rightTranslate_eq_mk_out, hout, h.2.1 q hq, ← mul_assoc]
  congr 1
  unfold heightRatio heightInverse
  rw [rightTranslate_eq_mk_out]
  have h5 : (heightPower rho m y : ℂ) ≠ 0 := by exact_mod_cast (heightPower_pos rho m y).ne'
  have h6 : (heightPower rho m (LeftCosetSpace.mk Γ (y.out * g)) : ℂ) ≠ 0 := by
    exact_mod_cast (heightPower_pos rho m _).ne'
  push_cast
  field_simp

theorem IsHeightRepresentative.exists_ne_zero {Fv : Lp ℂ 2 μQ} {c : AdelicGroupPoints F G → ℂ}
    (h : IsHeightRepresentative rho m Fv c) (hF : Fv ≠ 0) : ∃ y : Q, c y.out ≠ 0 := by
  by_contra hcon
  apply hF
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [h.2.2] with y hy
  rw [hy, Pi.zero_apply]
  have : c y.out = 0 := by
    by_contra hne
    exact hcon ⟨y, hne⟩
  rw [this, mul_zero]

theorem IsHeightRepresentative.memLp {Fv : Lp ℂ 2 μQ} {c : AdelicGroupPoints F G → ℂ}
    (h : IsHeightRepresentative rho m Fv c) :
    MemLp (fun y : Q => c y.out / (rationalLogHeight F G rho y : ℂ) ^ m) 2 μQ := by
  refine (Lp.memLp Fv).ae_eq ?_
  filter_upwards [h.2.2] with y hy
  rw [hy]
  unfold heightInverse heightPower
  push_cast
  rw [div_eq_inv_mul]

theorem IsHeightRepresentative.integral_mul_conj {Fv : Lp ℂ 2 μQ} {c : AdelicGroupPoints F G → ℂ}
    (h : IsHeightRepresentative rho m Fv c) (Θ : AdelicGroupPoints F G → ℂ)
    (hΘ : MemLp (fun y : Q => Θ y.out * (rationalLogHeight F G rho y : ℂ) ^ m) 2 μQ) :
    ∫ y, c y.out * (starRingEnd ℂ) (Θ y.out) ∂μQ = inner ℂ (hΘ.toLp _) Fv := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hΘ, h.2.2] with y h1 h2
  rw [h1, h2, RCLike.inner_apply]
  unfold heightInverse heightPower
  have hσ : (rationalLogHeight F G rho y : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (one_le_rationalLogHeight rho y)).ne'
  simp only [map_mul, map_pow, Complex.conj_ofReal]
  push_cast
  field_simp

theorem integral_rightTranslate_mul_conj (hG : IsConnectedReductive G) (f : Q → ℂ)
    (hf : MemLp f 2 μQ) (g : AdelicGroupPoints F G) (Θ : AdelicGroupPoints F G → ℂ)
    (hΘ : MemLp (fun y : Q => Θ y.out * (rationalLogHeight F G rho y : ℂ) ^ m) 2 μQ) :
    ∫ y, f (LeftCosetSpace.rightTranslate Γ g y) * (starRingEnd ℂ) (Θ y.out) ∂μQ =
      inner ℂ (hΘ.toLp _) (heightInverseMultiplication rho m
        (rationalQuotientL2RightAction hG g (hf.toLp f))) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  have hqmp := (measurePreserving_rightTranslate_of_reductive hG g).quasiMeasurePreserving
  filter_upwards [MemLp.coeFn_toLp hΘ,
    coeFn_heightInverseMultiplication rho m (rationalQuotientL2RightAction hG g (hf.toLp f)),
    coeFn_rightAction hG g (hf.toLp f), hqmp.ae_eq_comp (MemLp.coeFn_toLp hf)]
    with y h1 h2 h3 h4
  simp only [Function.comp_apply] at h4
  rw [h1, h2, h3, h4, RCLike.inner_apply]
  unfold heightInverse heightPower
  have hσ : (rationalLogHeight F G rho y : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (one_le_rationalLogHeight rho y)).ne'
  simp only [map_mul, map_pow, Complex.conj_ofReal]
  push_cast
  field_simp

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem exists_bound_heightPower_mk {K : Set (AdelicGroupPoints F G)} (hK : IsCompact K) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ b ∈ K, ‖(heightPower rho m (LeftCosetSpace.mk Γ b) : ℂ)‖ ≤ S := by
  have hcont : Continuous (adelicLogHeight F G rho) :=
    continuous_const.add ((continuous_const.max (continuous_adelicSourceNorm rho)).log
      fun x => (lt_max_of_lt_left one_pos).ne')
  obtain ⟨S, hS⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max S 0 ^ m, pow_nonneg (le_max_right _ _) m, fun b hb => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (heightPower_pos rho m _)]
  unfold heightPower
  refine pow_le_pow_left₀ (zero_le_one.trans (one_le_rationalLogHeight rho _)) ?_ m
  refine (rationalLogHeight_mk_le rho b).trans ?_
  exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hS b hb).trans (le_max_left _ _))

theorem memLp_indicator_heightPower_mul (Fv : Lp ℂ 2 μQ) {K : Set (AdelicGroupPoints F G)}
    (hK : IsCompact K) :
    MemLp (K.indicator fun b => (heightPower rho m (LeftCosetSpace.mk Γ b) : ℂ) *
      Fv (LeftCosetSpace.mk Γ b)) 2 (Measure.haar : Measure (AdelicGroupPoints F G)) := by
  obtain ⟨N, hN⟩ := exists_eLpNorm_compact_pullback_le (F := F) (G := G) hK
  obtain ⟨S, hS0, hS⟩ := exists_bound_heightPower_mk (rho := rho) (m := m) hK
  have hw : Measurable fun b => (heightPower rho m (LeftCosetSpace.mk Γ b) : ℂ) :=
    Complex.measurable_ofReal.comp ((measurable_heightPower rho m).comp
      (LeftCosetSpace.measurable_mk Γ))
  have hFm : Measurable (Fv : Q → ℂ) := (Lp.stronglyMeasurable Fv).measurable
  refine (hN _ S hw hS0 hS Fv).trans_lt (ENNReal.mul_lt_top ?_ (Lp.eLpNorm_lt_top Fv))
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.natCast_ne_top N))

variable (rho m) in
theorem exists_isHeightRepresentative_integrated (hG : IsConnectedReductive G)
    (φ : AdelicGroupPoints F G → ℂ) (hφm : Measurable φ) (hφb : ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C)
    (hφc : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ Fv : Lp ℂ 2 μQ, ∃ c : AdelicGroupPoints F G → ℂ,
      IsHeightRepresentative rho m
        (∫ g, φ g • weightedRightAction rho m hG g Fv ∂Measure.haar) c ∧
      ‖c 1‖ ≤ C * ‖Fv‖ := by
  obtain ⟨B, hB⟩ := hφc.isCompact.exists_bound_of_continuousOn
    (continuous_logHeightShift rho).continuousOn
  obtain ⟨N, hN⟩ := exists_eLpNorm_compact_pullback_le (F := F) (G := G) hφc.isCompact
  obtain ⟨S, hS0, hS⟩ := exists_bound_heightPower_mk (rho := rho) (m := m) hφc.isCompact
  have hw : Measurable fun b => (heightPower rho m (LeftCosetSpace.mk Γ b) : ℂ) :=
    Complex.measurable_ofReal.comp ((measurable_heightPower rho m).comp
      (LeftCosetSpace.measurable_mk Γ))
  refine ⟨(eLpNorm φ 2 (Measure.haar : Measure (AdelicGroupPoints F G))).toReal *
    ((ENNReal.ofReal S ^ (2 : ℝ) * N) ^ (1 / 2 : ℝ)).toReal, fun Fv => ?_⟩
  set u : AdelicGroupPoints F G → ℂ := fun b =>
    (heightPower rho m (LeftCosetSpace.mk Γ b) : ℂ) * Fv (LeftCosetSpace.mk Γ b) with hudef
  set c : AdelicGroupPoints F G → ℂ := fun x =>
    ∫ g, φ g * u (x * g) ∂(Measure.haar : Measure (AdelicGroupPoints F G)) with hcdef
  have hc_eq : c = fun x => ∫ b, φ (x⁻¹ * b) * u b
      ∂(Measure.haar : Measure (AdelicGroupPoints F G)) := by
    funext x
    rw [hcdef, ← integral_mul_left_eq_self (fun b => φ (x⁻¹ * b) * u b) x]
    simp only [inv_mul_cancel_left]
  have hu_inv : ∀ q ∈ Γ, ∀ b, u (q * b) = u b := by
    intro q hq b
    simp only [hudef]
    rw [show LeftCosetSpace.mk Γ (q * b) = LeftCosetSpace.mk Γ b from
      LeftCosetSpace.mk_subgroup_mul Γ ⟨q, hq⟩ b]
  refine ⟨c, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hc_eq]
    exact Langlands.Analysis.continuous_integral_leftTranslate_mul _ φ hφm hφb hφc u
      fun K hK => memLp_indicator_heightPower_mul (rho := rho) (m := m) Fv hK
  · intro q hq x
    simp only [hcdef, mul_assoc]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by
      simp only [hu_inv q hq (x * g)])
  · have hint : Integrable φ (Measure.haar : Measure (AdelicGroupPoints F G)) := by
      obtain ⟨M, hM⟩ := hφb
      exact (memLp_one_iff_integrable.mp
        (hφc.memLp_of_bound hφm.aestronglyMeasurable M (Filter.Eventually.of_forall hM)))
    have hact : Measurable (fun p : Q × AdelicGroupPoints F G =>
        LeftCosetSpace.rightTranslate Γ p.2 p.1) := by
      have : Continuous (fun p : Q × AdelicGroupPoints F G =>
          LeftCosetSpace.rightTranslate Γ p.2 p.1) :=
        continuous_smul.comp ((MulOpposite.continuous_op.comp continuous_snd).prodMk
          continuous_fst)
      exact this.measurable
    have hh : Measurable (fun p : Q × AdelicGroupPoints F G => heightRatio rho m p.2 p.1) :=
      Complex.measurable_ofReal.comp (((measurable_heightPower rho m).comp hact).div
        ((measurable_heightPower rho m).comp measurable_fst))
    have hpt := Langlands.Analysis.weightedTranslationPointwise μQ Measure.haar
      (fun y g => LeftCosetSpace.rightTranslate Γ g y) hact
      (fun g => measurePreserving_rightTranslate_of_reductive hG g)
      (fun g => weightedRightAction rho m hG g) (fun y g => heightRatio rho m g y) hh φ hφm hint
      ((1 + B) ^ m)
      (fun y g hg => (norm_heightRatio_le rho m g y).trans (pow_le_pow_left₀
        (by linarith [logHeightShift_nonneg rho g]) (by
          have := hB g (subset_tsupport φ hg)
          rw [Real.norm_eq_abs] at this
          linarith [le_abs_self (logHeightShift rho g)]) m))
      (fun g φ' => coeFn_weightedRightOperator rho m hG g φ') Fv
      (Langlands.Analysis.integrable_smul_orbit_of_test Measure.haar _
        (isContinuousRepresentation_weightedRightAction rho m hG) φ hφm hφb hφc Fv)
    refine hpt.trans (Filter.Eventually.of_forall fun y => ?_)
    simp only [hcdef]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [hudef]
    rw [rightTranslate_eq_mk_out]
    unfold heightRatio heightInverse
    rw [rightTranslate_eq_mk_out]
    have h5 : (heightPower rho m y : ℂ) ≠ 0 := by exact_mod_cast (heightPower_pos rho m y).ne'
    push_cast
    field_simp
  · have h1 : c 1 = ∫ b, φ b * u b ∂(Measure.haar : Measure (AdelicGroupPoints F G)) := by
      rw [hc_eq]
      simp only [inv_one, one_mul]
    rw [h1]
    have hmem := memLp_indicator_heightPower_mul (rho := rho) (m := m) Fv hφc.isCompact
    refine (Langlands.Analysis.norm_integral_mul_le _ φ hφm hφb hφc u (tsupport φ) le_rfl
      hmem).trans ?_
    rw [mul_assoc]
    gcongr
    rw [Lp.norm_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        (ENNReal.natCast_ne_top N))) (Lp.eLpNorm_lt_top Fv).ne) (hN _ S hw hS0 hS Fv)

end Langlands.Global
