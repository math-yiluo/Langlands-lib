import Langlands.BaseChange.WeylHaarScaling
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OppositeUnipotentDisplacement

/-! # Regularized integrals of asymptotically homogeneous functions on a local field -/

noncomputable section

open MeasureTheory
open scoped NNReal Topology

namespace Langlands.KazhdanPatterson

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "‖" x "‖ₐ" => LocalField.residueNormalizedAbsoluteValue F x

/-! ### The residue-normalized absolute value -/

section Topology

theorem isCompact_residueAbsBall (R : ℝ) : IsCompact {x : F | ‖x‖ₐ ≤ R} :=
  LocalField.isCompact_residueNormalizedAbsoluteValue_le F R

theorem continuous_residueAbs : Continuous fun x : F => ‖x‖ₐ :=
  Plancherel.continuous_residueNormalizedAbsoluteValue F

/-- Ultrametric absorption: a strictly smaller summand does not change the absolute value. -/
theorem residueAbs_add_eq_of_lt {x e : F} (h : ‖e‖ₐ < ‖x‖ₐ) : ‖x + e‖ₐ = ‖x‖ₐ := by
  apply le_antisymm
  · exact (LocalField.residueNormalizedAbsoluteValue_add_le_max F x e).trans (max_le le_rfl h.le)
  · have h₁ := LocalField.residueNormalizedAbsoluteValue_add_le_max F (x + e) (-e)
    rw [add_neg_cancel_right, AbsoluteValue.map_neg] at h₁
    rcases le_max_iff.mp h₁ with h₂ | h₂
    · exact h₂
    · exact absurd h₂ (not_le.mpr h)

/-- There are `n`-th powers of units of arbitrarily large absolute value. -/
theorem exists_unit_pow_residueAbs_ge {n : ℕ} (hn : n ≠ 0) (A : ℝ) :
    ∃ y : Fˣ, A ≤ ‖(y : F)‖ₐ ^ n := by
  have hq : (1 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
    exact_mod_cast LocalField.residueCardinality_gt_one F
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt A hq
  refine ⟨(Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F))⁻¹ ^ k, ?_⟩
  have habs : ‖(((Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F))⁻¹ ^ k :
      Fˣ) : F)‖ₐ = (LocalField.residueCardinality F : ℝ) ^ k := by
    simp [map_pow, map_inv₀, LocalField.residueNormalizedAbsoluteValue_uniformizer]
  rw [habs]
  exact hk.le.trans (le_self_pow₀ (one_le_pow₀ hq.le) hn)

/-- A function that is invariant under translation by every element of a ball is continuous. -/
theorem continuous_of_uniformlyLocallyConstant {E : Type*} [TopologicalSpace E] {φ : F → E}
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ c e, ‖e‖ₐ ≤ δ → φ (c + e) = φ c) : Continuous φ := by
  apply continuous_iff_continuousAt.mpr
  intro c
  have hopen : IsOpen {x : F | ‖x - c‖ₐ < δ} :=
    isOpen_lt (continuous_residueAbs.comp (continuous_id.sub continuous_const)) continuous_const
  have hmem : c ∈ {x : F | ‖x - c‖ₐ < δ} := by
    simp only [Set.mem_ofPred_eq, sub_self, map_zero]
    exact hδ
  have hev : ∀ᶠ x in 𝓝 c, φ x = φ c := by
    filter_upwards [hopen.mem_nhds hmem] with x hx
    have := h c (x - c) (le_of_lt hx)
    rwa [add_sub_cancel] at this
  exact tendsto_nhds_of_eventually_eq hev

end Topology

/-! ### Regularizable functions -/

/-- The class of functions regularized by `kpRegularizedIntegral`: functions on `F` that are
invariant under translation by a fixed ball, and that far out are homogeneous with multiplier `κ`
under multiplication by `n`-th powers. -/
structure IsKPRegularizable (n : ℕ) (κ : Fˣ → ℂ) (φ : F → ℂ) : Prop where
  uniform : ∃ δ : ℝ, 0 < δ ∧ ∀ c e : F, ‖e‖ₐ ≤ δ → φ (c + e) = φ c
  homogeneous : ∃ R : ℝ, ∀ (c : F) (y : Fˣ), R < ‖c‖ₐ → R < ‖(y : F) ^ n * c‖ₐ →
    φ ((y : F) ^ n * c) = κ y * φ c

variable (n : ℕ)

/-- The difference `φ(yⁿ c) - κ(y) φ(c)`, which has compact support for regularizable `φ`. -/
def kpScaleDifference (κ : Fˣ → ℂ) (y : Fˣ) (φ : F → ℂ) (c : F) : ℂ :=
  φ ((y : F) ^ n * c) - κ y * φ c

/-- The factor `|y|^{-n} - κ(y)` by which the scale difference multiplies integrals. -/
def kpScaleFactor (κ : Fˣ → ℂ) (y : Fˣ) : ℂ :=
  ((‖(y : F)‖ₐ ^ n)⁻¹ : ℝ) - κ y

variable {n}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Scale differences for two parameters commute. -/
theorem kpScaleDifference_comm (κ : Fˣ → ℂ) (y y' : Fˣ) (φ : F → ℂ) :
    kpScaleDifference n κ y (kpScaleDifference n κ y' φ) =
      kpScaleDifference n κ y' (kpScaleDifference n κ y φ) := by
  funext c
  simp only [kpScaleDifference]
  rw [← mul_assoc, ← mul_assoc, mul_comm ((y : F) ^ n) ((y' : F) ^ n)]
  ring

namespace IsKPRegularizable

variable {κ : Fˣ → ℂ} {φ ψ : F → ℂ}

theorem continuous (h : IsKPRegularizable n κ φ) : Continuous φ := by
  obtain ⟨δ, hδ, hφ⟩ := h.uniform
  exact continuous_of_uniformlyLocallyConstant hδ hφ

theorem hasCompactSupport_scaleDifference (h : IsKPRegularizable n κ φ) (y : Fˣ) :
    HasCompactSupport (kpScaleDifference n κ y φ) := by
  obtain ⟨R, hR⟩ := h.homogeneous
  have hy : 0 < ‖(y : F)‖ₐ ^ n := pow_pos ((AbsoluteValue.pos_iff _).mpr y.ne_zero) n
  apply HasCompactSupport.intro (isCompact_residueAbsBall (max R (R / ‖(y : F)‖ₐ ^ n)))
  intro c hc
  simp only [Set.mem_ofPred_eq, not_le, max_lt_iff] at hc
  have h₁ : R < ‖(y : F) ^ n * c‖ₐ := by
    rw [map_mul, map_pow]
    rw [div_lt_iff₀ hy] at hc
    linarith [hc.2]
  simp only [kpScaleDifference, hR c y hc.1 h₁, sub_self]

/-- Far out, a regularizable function is invariant under translation by any fixed element. -/
theorem eventually_translate (hφ : IsKPRegularizable n κ φ) (hn : n ≠ 0) (b : F) :
    ∃ R : ℝ, ∀ c : F, R < ‖c‖ₐ → φ (c + b) = φ c := by
  obtain ⟨δ, hδ, hu⟩ := hφ.uniform
  obtain ⟨S, hs⟩ := hφ.homogeneous
  obtain ⟨y, hy⟩ := exists_unit_pow_residueAbs_ge (F := F) hn (‖b‖ₐ / δ)
  set a : F := (y : F) ^ n with ha_def
  have ha : a ≠ 0 := pow_ne_zero _ y.ne_zero
  have ha' : 0 < ‖a‖ₐ := (AbsoluteValue.pos_iff _).mpr ha
  have hay : ‖a‖ₐ = ‖(y : F)‖ₐ ^ n := by rw [ha_def, map_pow]
  refine ⟨max (max S (S * ‖a‖ₐ)) ‖b‖ₐ, fun c hc => ?_⟩
  simp only [max_lt_iff] at hc
  obtain ⟨⟨hcS, hcSa⟩, hcb⟩ := hc
  set c₀ := a⁻¹ * c with hc₀_def
  set b₀ := a⁻¹ * b with hb₀_def
  have hc₀a : a * c₀ = c := by rw [hc₀_def, mul_inv_cancel_left₀ ha]
  have hb₀a : a * b₀ = b := by rw [hb₀_def, mul_inv_cancel_left₀ ha]
  have habs₀ : ∀ x : F, ‖a⁻¹ * x‖ₐ = ‖x‖ₐ / ‖a‖ₐ := fun x => by
    rw [map_mul, map_inv₀, inv_mul_eq_div]
  have hb₀ : ‖b₀‖ₐ ≤ δ := by
    rw [hb₀_def, habs₀, div_le_iff₀ ha']
    rw [div_le_iff₀ hδ, ← hay, mul_comm] at hy
    exact hy
  have hc₀ : S < ‖c₀‖ₐ := by
    rw [hc₀_def, habs₀, lt_div_iff₀ ha']
    exact hcSa
  have hbc₀ : ‖b₀‖ₐ < ‖c₀‖ₐ := by
    rw [hc₀_def, hb₀_def, habs₀, habs₀]
    exact div_lt_div_of_pos_right hcb ha'
  have hcb₀ : S < ‖c₀ + b₀‖ₐ := by rw [residueAbs_add_eq_of_lt hbc₀]; exact hc₀
  have hcb' : S < ‖(y : F) ^ n * (c₀ + b₀)‖ₐ := by
    rw [← ha_def, mul_add, hc₀a, hb₀a, residueAbs_add_eq_of_lt hcb]
    exact hcS
  have hc' : S < ‖(y : F) ^ n * c₀‖ₐ := by rw [← ha_def, hc₀a]; exact hcS
  calc φ (c + b) = φ ((y : F) ^ n * (c₀ + b₀)) := by rw [← ha_def, mul_add, hc₀a, hb₀a]
    _ = κ y * φ (c₀ + b₀) := hs _ y hcb₀ hcb'
    _ = κ y * φ c₀ := by rw [hu c₀ b₀ hb₀]
    _ = φ ((y : F) ^ n * c₀) := (hs c₀ y hc₀ hc').symm
    _ = φ c := by rw [← ha_def, hc₀a]

theorem add (hφ : IsKPRegularizable n κ φ) (hψ : IsKPRegularizable n κ ψ) :
    IsKPRegularizable n κ (φ + ψ) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := hφ.uniform
  obtain ⟨δ₂, hδ₂, h₂⟩ := hψ.uniform
  obtain ⟨S₁, s₁⟩ := hφ.homogeneous
  obtain ⟨S₂, s₂⟩ := hψ.homogeneous
  refine ⟨⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun c e he => ?_⟩, ⟨max S₁ S₂, fun c y hc hyc => ?_⟩⟩
  · simp only [Pi.add_apply, h₁ c e (he.trans (min_le_left _ _)),
      h₂ c e (he.trans (min_le_right _ _))]
  · simp only [Pi.add_apply,
      s₁ c y (lt_of_le_of_lt (le_max_left _ _) hc) (lt_of_le_of_lt (le_max_left _ _) hyc),
      s₂ c y (lt_of_le_of_lt (le_max_right _ _) hc) (lt_of_le_of_lt (le_max_right _ _) hyc),
      mul_add]

theorem const_mul (hφ : IsKPRegularizable n κ φ) (a : ℂ) :
    IsKPRegularizable n κ (fun c => a * φ c) := by
  obtain ⟨δ, hδ, h⟩ := hφ.uniform
  obtain ⟨S, s⟩ := hφ.homogeneous
  exact ⟨⟨δ, hδ, fun c e he => by rw [h c e he]⟩, ⟨S, fun c y hc hyc => by rw [s c y hc hyc]; ring⟩⟩

theorem comp_mul (hφ : IsKPRegularizable n κ φ) {d : F} (hd : d ≠ 0) :
    IsKPRegularizable n κ (fun c => φ (d * c)) := by
  have hd' : 0 < ‖d‖ₐ := (AbsoluteValue.pos_iff _).mpr hd
  obtain ⟨δ, hδ, h⟩ := hφ.uniform
  obtain ⟨S, s⟩ := hφ.homogeneous
  refine ⟨⟨δ / ‖d‖ₐ, div_pos hδ hd', fun c e he => ?_⟩, ⟨S / ‖d‖ₐ, fun c y hc hyc => ?_⟩⟩
  · rw [mul_add]
    apply h
    rw [map_mul]
    rw [le_div_iff₀ hd'] at he
    linarith
  · rw [div_lt_iff₀ hd'] at hc hyc
    rw [mul_left_comm]
    apply s
    · rw [map_mul]; linarith
    · rw [show (y : F) ^ n * (d * c) = d * ((y : F) ^ n * c) by ring, map_mul]
      linarith

theorem comp_add (hφ : IsKPRegularizable n κ φ) (hn : n ≠ 0) (b : F) :
    IsKPRegularizable n κ (fun c => φ (c + b)) := by
  obtain ⟨δ, hδ, h⟩ := hφ.uniform
  obtain ⟨S, s⟩ := hφ.homogeneous
  obtain ⟨T, t⟩ := hφ.eventually_translate hn b
  refine ⟨⟨δ, hδ, fun c e he => ?_⟩, ⟨max S T, fun c y hc hyc => ?_⟩⟩
  · rw [add_right_comm]
    exact h _ e he
  · simp only [max_lt_iff] at hc hyc
    rw [t _ hyc.2, t _ hc.2]
    exact s c y hc.1 hyc.1

end IsKPRegularizable

/-! ### Haar measure -/

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- Additive Haar measure scales by the inverse residue-normalized absolute value under
multiplication. -/
theorem integral_comp_mul_left_abs (φ : F → ℂ) {d : F} (hd : d ≠ 0) :
    ∫ c, φ (d * c) ∂μ = ((‖d‖ₐ)⁻¹ : ℝ) * ∫ c, φ c ∂μ := by
  have h := integral_map_equiv (μ := μ) (MeasurableEquiv.mulLeft₀ d hd) φ
  have hm : μ.map (MeasurableEquiv.mulLeft₀ d hd) =
      ((BaseChange.residueAbsoluteNNReal F d)⁻¹ : ℝ≥0) • μ :=
    BaseChange.map_mul_residueAbsolute F μ d hd
  rw [hm, integral_smul_nnreal_measure] at h
  calc ∫ c, φ (d * c) ∂μ = ∫ c, φ (MeasurableEquiv.mulLeft₀ d hd c) ∂μ := rfl
    _ = _ := by
      rw [← h, NNReal.smul_def, Complex.real_smul, NNReal.coe_inv]
      rfl

theorem integrable_comp_mul_left {φ : F → ℂ} (hφ : Integrable φ μ) {d : F} (hd : d ≠ 0) :
    Integrable (fun c => φ (d * c)) μ := by
  have hm : μ.map (MeasurableEquiv.mulLeft₀ d hd) =
      ((BaseChange.residueAbsoluteNNReal F d)⁻¹ : ℝ≥0) • μ :=
    BaseChange.map_mul_residueAbsolute F μ d hd
  have h : Integrable φ (μ.map (MeasurableEquiv.mulLeft₀ d hd)) := by
    rw [hm]
    exact hφ.smul_measure_nnreal
  exact (integrable_map_equiv (MeasurableEquiv.mulLeft₀ d hd) φ).mp h

theorem measurableSet_residueAbsBall (R : ℝ) : MeasurableSet {x : F | ‖x‖ₐ ≤ R} :=
  (isClosed_le continuous_residueAbs continuous_const).measurableSet

theorem integrable_indicator_residueAbsBall {φ : F → ℂ} (hφ : Continuous φ) (R : ℝ) :
    Integrable ({x : F | ‖x‖ₐ ≤ R}.indicator φ) μ :=
  (hφ.continuousOn.integrableOn_compact' (isCompact_residueAbsBall R)
    (measurableSet_residueAbsBall R)).integrable_indicator (measurableSet_residueAbsBall R)

namespace IsKPRegularizable

variable {κ : Fˣ → ℂ} {φ : F → ℂ}

theorem integrable_scaleDifference (h : IsKPRegularizable n κ φ) (y : Fˣ) :
    Integrable (kpScaleDifference n κ y φ) μ := by
  apply Continuous.integrable_of_hasCompactSupport _ (h.hasCompactSupport_scaleDifference y)
  exact (h.continuous.comp (continuous_const.mul continuous_id)).sub
    (continuous_const.mul h.continuous)

omit [MeasurableSpace F] [BorelSpace F] in
/-- The translation difference `φ(c + b) - φ(c)` agrees with that of a truncation of `φ` to a
ball containing `b`. -/
theorem exists_translate_sub_eq_indicator (hφ : IsKPRegularizable n κ φ) (hn : n ≠ 0) (b : F) :
    ∃ R : ℝ, (fun c => φ (c + b) - φ c) =
      fun c => {x : F | ‖x‖ₐ ≤ R}.indicator φ (c + b) - {x : F | ‖x‖ₐ ≤ R}.indicator φ c := by
  obtain ⟨R₀, hR₀⟩ := hφ.eventually_translate hn b
  refine ⟨max R₀ ‖b‖ₐ, funext fun c => ?_⟩
  by_cases hc : ‖c‖ₐ ≤ max R₀ ‖b‖ₐ
  · have hcb : ‖c + b‖ₐ ≤ max R₀ ‖b‖ₐ :=
      (LocalField.residueNormalizedAbsoluteValue_add_le_max F c b).trans
        (max_le hc (le_max_right _ _))
    rw [Set.indicator_of_mem (show c + b ∈ {x : F | ‖x‖ₐ ≤ max R₀ ‖b‖ₐ} from hcb),
      Set.indicator_of_mem (show c ∈ {x : F | ‖x‖ₐ ≤ max R₀ ‖b‖ₐ} from hc)]
  · rw [not_le, max_lt_iff] at hc
    have hcb : ¬ ‖c + b‖ₐ ≤ max R₀ ‖b‖ₐ := by
      rw [residueAbs_add_eq_of_lt hc.2, not_le, max_lt_iff]
      exact hc
    have hc' : ¬ ‖c‖ₐ ≤ max R₀ ‖b‖ₐ := by
      rw [not_le, max_lt_iff]
      exact hc
    rw [Set.indicator_of_notMem (show c + b ∉ {x : F | ‖x‖ₐ ≤ max R₀ ‖b‖ₐ} from hcb),
      Set.indicator_of_notMem (show c ∉ {x : F | ‖x‖ₐ ≤ max R₀ ‖b‖ₐ} from hc'), hR₀ c hc.1]
    simp

theorem integrable_translate_sub (hφ : IsKPRegularizable n κ φ) (hn : n ≠ 0) (b : F) :
    Integrable (fun c => φ (c + b) - φ c) μ := by
  obtain ⟨R, hR⟩ := hφ.exists_translate_sub_eq_indicator hn b
  rw [hR]
  exact ((integrable_indicator_residueAbsBall μ hφ.continuous R).comp_add_right b).sub
    (integrable_indicator_residueAbsBall μ hφ.continuous R)

/-- The translation difference of a regularizable function has integral zero. -/
theorem integral_translate_sub (hφ : IsKPRegularizable n κ φ) (hn : n ≠ 0) (b : F) :
    ∫ c, (φ (c + b) - φ c) ∂μ = 0 := by
  obtain ⟨R, hR⟩ := hφ.exists_translate_sub_eq_indicator hn b
  rw [hR, integral_sub ((integrable_indicator_residueAbsBall μ hφ.continuous R).comp_add_right b)
    (integrable_indicator_residueAbsBall μ hφ.continuous R), integral_add_right_eq_self, sub_self]

end IsKPRegularizable

/-- The integral of a scale difference of an integrable function. -/
theorem integral_kpScaleDifference {κ : Fˣ → ℂ} {ψ : F → ℂ} (hψ : Integrable ψ μ) (y : Fˣ) :
    ∫ c, kpScaleDifference n κ y ψ c ∂μ = kpScaleFactor n κ y * ∫ c, ψ c ∂μ := by
  have hy : ((y : F) ^ n) ≠ 0 := pow_ne_zero n y.ne_zero
  simp only [kpScaleDifference]
  rw [integral_sub (integrable_comp_mul_left μ hψ hy) (hψ.const_mul _), integral_const_mul,
    integral_comp_mul_left_abs μ ψ hy, kpScaleFactor, sub_mul, map_pow]

open Classical in
/-- The regularized integral of `φ` with respect to the multiplier `κ`. The definition chooses
one `y` with `κ(y) ≠ |y|^{-n}` and takes `(|y|^{-n} - κ(y))⁻¹ ∫ (φ(yⁿ c) - κ(y) φ(c)) dc`; it is
`0` when no such `y` exists. For regularizable `φ` any admissible `y` gives the same value
(`kpRegularizedIntegral_eq`). -/
def kpRegularizedIntegral (n : ℕ) (κ : Fˣ → ℂ) (φ : F → ℂ) : ℂ :=
  if h : ∃ y : Fˣ, kpScaleFactor n κ y ≠ 0 then
    (kpScaleFactor n κ h.choose)⁻¹ * ∫ c, kpScaleDifference n κ h.choose φ c ∂μ
  else 0

variable {μ}

/-- The regularized integral may be computed with any admissible parameter. -/
theorem kpRegularizedIntegral_eq {κ : Fˣ → ℂ} {φ : F → ℂ} (hφ : IsKPRegularizable n κ φ)
    {y : Fˣ} (hy : kpScaleFactor n κ y ≠ 0) :
    kpRegularizedIntegral μ n κ φ =
      (kpScaleFactor n κ y)⁻¹ * ∫ c, kpScaleDifference n κ y φ c ∂μ := by
  have hex : ∃ y : Fˣ, kpScaleFactor n κ y ≠ 0 := ⟨y, hy⟩
  rw [kpRegularizedIntegral, dite_eq_left hex]
  set y' := hex.choose
  have hy' : kpScaleFactor n κ y' ≠ 0 := hex.choose_spec
  have h₁ := integral_kpScaleDifference μ (n := n) (κ := κ) (hφ.integrable_scaleDifference μ y') y
  have h₂ := integral_kpScaleDifference μ (n := n) (κ := κ) (hφ.integrable_scaleDifference μ y) y'
  rw [kpScaleDifference_comm] at h₁
  rw [h₁] at h₂
  field_simp
  linear_combination h₂

omit [BorelSpace F] [μ.IsAddHaarMeasure] in
/-- Without an admissible parameter the regularized integral vanishes. -/
theorem kpRegularizedIntegral_of_forall {κ : Fˣ → ℂ} {φ : F → ℂ}
    (h : ∀ y : Fˣ, kpScaleFactor n κ y = 0) : kpRegularizedIntegral μ n κ φ = 0 := by
  have hex : ¬ ∃ y : Fˣ, kpScaleFactor n κ y ≠ 0 := fun ⟨y, hy⟩ => hy (h y)
  rw [kpRegularizedIntegral, dite_eq_right hex]

/-- If an admissible scale exists, the regularized integral of an integrable regularizable
function is its integral. -/
theorem kpRegularizedIntegral_eq_integral {κ : Fˣ → ℂ} {φ : F → ℂ}
    (hφ : IsKPRegularizable n κ φ) (hi : Integrable φ μ) (hκ : ∃ y : Fˣ, kpScaleFactor n κ y ≠ 0) :
    kpRegularizedIntegral μ n κ φ = ∫ c, φ c ∂μ := by
  obtain ⟨y, hy⟩ := hκ
  rw [kpRegularizedIntegral_eq hφ hy, integral_kpScaleDifference μ hi y, ← mul_assoc,
    inv_mul_cancel₀ hy, one_mul]

variable {κ : Fˣ → ℂ} {φ ψ : F → ℂ}

theorem kpRegularizedIntegral_add (hφ : IsKPRegularizable n κ φ) (hψ : IsKPRegularizable n κ ψ) :
    kpRegularizedIntegral μ n κ (φ + ψ) =
      kpRegularizedIntegral μ n κ φ + kpRegularizedIntegral μ n κ ψ := by
  by_cases hex : ∃ y : Fˣ, kpScaleFactor n κ y ≠ 0
  · obtain ⟨y, hy⟩ := hex
    rw [kpRegularizedIntegral_eq (hφ.add hψ) hy, kpRegularizedIntegral_eq hφ hy,
      kpRegularizedIntegral_eq hψ hy, ← mul_add,
      ← integral_add (hφ.integrable_scaleDifference μ y) (hψ.integrable_scaleDifference μ y)]
    congr 2
    funext c
    simp only [kpScaleDifference, Pi.add_apply]
    ring
  · push Not at hex
    rw [kpRegularizedIntegral_of_forall hex, kpRegularizedIntegral_of_forall hex,
      kpRegularizedIntegral_of_forall hex, add_zero]

theorem kpRegularizedIntegral_const_mul (hφ : IsKPRegularizable n κ φ) (a : ℂ) :
    kpRegularizedIntegral μ n κ (fun c => a * φ c) = a * kpRegularizedIntegral μ n κ φ := by
  by_cases hex : ∃ y : Fˣ, kpScaleFactor n κ y ≠ 0
  · obtain ⟨y, hy⟩ := hex
    rw [kpRegularizedIntegral_eq (hφ.const_mul a) hy, kpRegularizedIntegral_eq hφ hy,
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    congr 1
    funext c
    simp only [kpScaleDifference]
    ring
  · push Not at hex
    rw [kpRegularizedIntegral_of_forall hex, kpRegularizedIntegral_of_forall hex, mul_zero]

/-- Rescaling the variable by `d` multiplies the regularized integral by `|d|⁻¹`. -/
theorem kpRegularizedIntegral_comp_mul (hφ : IsKPRegularizable n κ φ) {d : F} (hd : d ≠ 0) :
    kpRegularizedIntegral μ n κ (fun c => φ (d * c)) =
      ((‖d‖ₐ)⁻¹ : ℝ) * kpRegularizedIntegral μ n κ φ := by
  by_cases hex : ∃ y : Fˣ, kpScaleFactor n κ y ≠ 0
  · obtain ⟨y, hy⟩ := hex
    rw [kpRegularizedIntegral_eq (hφ.comp_mul hd) hy, kpRegularizedIntegral_eq hφ hy]
    have hpt : (kpScaleDifference n κ y fun c => φ (d * c)) =
        fun c => kpScaleDifference n κ y φ (d * c) := by
      funext c
      simp only [kpScaleDifference]
      rw [mul_left_comm]
    rw [hpt, integral_comp_mul_left_abs μ _ hd]
    ring
  · push Not at hex
    rw [kpRegularizedIntegral_of_forall hex, kpRegularizedIntegral_of_forall hex, mul_zero]

/-- The regularized integral is translation invariant. -/
theorem kpRegularizedIntegral_comp_add (hφ : IsKPRegularizable n κ φ) (hn : n ≠ 0) (b : F) :
    kpRegularizedIntegral μ n κ (fun c => φ (c + b)) = kpRegularizedIntegral μ n κ φ := by
  by_cases hex : ∃ y : Fˣ, kpScaleFactor n κ y ≠ 0
  · obtain ⟨y, hy⟩ := hex
    rw [kpRegularizedIntegral_eq (hφ.comp_add hn b) hy, kpRegularizedIntegral_eq hφ hy]
    congr 1
    have ha : (y : F) ^ n ≠ 0 := pow_ne_zero _ y.ne_zero
    set b' := ((y : F) ^ n)⁻¹ * b with hb'
    have hpt : (kpScaleDifference n κ y fun c => φ (c + b)) = fun c =>
        kpScaleDifference n κ y φ (c + b') +
          κ y * ((φ (c + b') - φ c) - (φ (c + b) - φ c)) := by
      funext c
      have h₁ : (y : F) ^ n * (c + b') = (y : F) ^ n * c + b := by
        rw [mul_add, hb', mul_inv_cancel_left₀ ha]
      simp only [kpScaleDifference]
      rw [h₁]
      ring
    have i₁ := (hφ.integrable_scaleDifference μ y).comp_add_right b'
    have i₂ := hφ.integrable_translate_sub μ hn b'
    have i₃ := hφ.integrable_translate_sub μ hn b
    have i₄ : Integrable (fun c => κ y * ((φ (c + b') - φ c) - (φ (c + b) - φ c))) μ :=
      (i₂.sub i₃).const_mul _
    rw [hpt]
    beta_reduce
    rw [integral_add i₁ i₄, integral_const_mul, integral_sub i₂ i₃,
      hφ.integral_translate_sub μ hn b', hφ.integral_translate_sub μ hn b,
      integral_add_right_eq_self (kpScaleDifference n κ y φ) b']
    simp
  · push Not at hex
    rw [kpRegularizedIntegral_of_forall hex, kpRegularizedIntegral_of_forall hex]

end Langlands.KazhdanPatterson

end
