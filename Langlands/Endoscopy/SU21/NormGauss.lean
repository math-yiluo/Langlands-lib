import Langlands.Endoscopy.SU21.NormPushforward
import Langlands.LocalFactor.Abelian.ZetaConvergence
import Langlands.LocalFactor.Abelian.ZetaAnalysisHelpers
import Langlands.HarmonicAnalysis.PadicScalarHaarScalingProof
import Langlands.Group.GL.NormalizedCharacter

/-! # Quadratic Gauss integrals along the norm of a quadratic extension -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.HarmonicAnalysis Langlands.LocalClassField
open scoped NNReal ENNReal Topology

namespace Langlands.Endoscopy.SU21.NormInduction

universe u v

/-- If translation by `y` preserves `S` and multiplies `g` on `S` by `c`, then the integral of
`g` over `S` is multiplied by `c`. -/
theorem integral_indicator_eq_mul_of_add {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] (μ : Measure G) [μ.IsAddRightInvariant] (S : Set G) (g : G → ℂ)
    (y : G) (c : ℂ) (hS : ∀ x, x + y ∈ S ↔ x ∈ S) (hg : ∀ x ∈ S, g (x + y) = c * g x) :
    ∫ x, S.indicator g x ∂μ = c * ∫ x, S.indicator g x ∂μ := by
  calc ∫ x, S.indicator g x ∂μ = ∫ x, S.indicator g (x + y) ∂μ :=
        (integral_add_right_eq_self (μ := μ) (fun x => S.indicator g x) y).symm
    _ = ∫ x, c * S.indicator g x ∂μ := by
        congr 1
        funext x
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem ((hS x).2 hx), Set.indicator_of_mem hx, hg x hx]
        · rw [Set.indicator_of_notMem (mt (hS x).1 hx), Set.indicator_of_notMem hx, mul_zero]
    _ = c * ∫ x, S.indicator g x ∂μ := integral_const_mul _ _

/-- The vanishing form of `integral_indicator_eq_mul_of_add`, for a factor `c ≠ 1`. -/
theorem integral_indicator_eq_zero_of_add {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] (μ : Measure G) [μ.IsAddRightInvariant] (S : Set G) (g : G → ℂ)
    (y : G) (c : ℂ) (hS : ∀ x, x + y ∈ S ↔ x ∈ S) (hg : ∀ x ∈ S, g (x + y) = c * g x)
    (hc : c ≠ 1) : ∫ x, S.indicator g x ∂μ = 0 := by
  have h := integral_indicator_eq_mul_of_add μ S g y c hS hg
  have h' : (1 - c) * ∫ x, S.indicator g x ∂μ = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr (Ne.symm hc))

section Field

variable {q : ℕ} [Fact q.Prime] {K : PadicField.{u} q} (T : K.TopologicalData)

theorem normalizedAbs_neg (x : K.Carrier) : T.normalizedAbs (-x) = T.normalizedAbs x := by
  have h1 : T.normalizedAbs (-1) = 1 := by
    have h := T.normalizedAbs_mul (-1) (-1)
    rw [neg_one_mul, neg_neg, T.normalizedAbs_one] at h
    rcases mul_self_eq_one_iff.mp h.symm with h' | h'
    · exact h'
    · have := T.normalizedAbs_nonneg (-1)
      linarith
  rw [neg_eq_neg_one_mul, T.normalizedAbs_mul, h1, one_mul]

/-- The strict ultrametric equality. -/
theorem normalizedAbs_add_eq_of_lt {x y : K.Carrier}
    (h : T.normalizedAbs y < T.normalizedAbs x) :
    T.normalizedAbs (x + y) = T.normalizedAbs x := by
  apply le_antisymm
  · exact (T.normalizedAbs_add_le_max x y).trans (max_le le_rfl h.le)
  · have h1 := T.normalizedAbs_add_le_max (x + y) (-y)
    rw [add_neg_cancel_right, normalizedAbs_neg] at h1
    rcases le_max_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.mpr h)

/-- Closed balls about zero are stable under translation by their own elements. -/
theorem add_mem_ball_iff {R : ℝ} {y : K.Carrier} (hy : T.normalizedAbs y ≤ R)
    (x : K.Carrier) : T.normalizedAbs (x + y) ≤ R ↔ T.normalizedAbs x ≤ R := by
  constructor
  · intro h
    have h1 := T.normalizedAbs_add_le_max (x + y) (-y)
    rw [add_neg_cancel_right, normalizedAbs_neg] at h1
    exact h1.trans (max_le h hy)
  · intro h
    exact (T.normalizedAbs_add_le_max x y).trans (max_le h hy)

theorem normalizedAbs_div (x y : K.Carrier) :
    T.normalizedAbs (x / y) = T.normalizedAbs x / T.normalizedAbs y := by
  by_cases hy : y = 0
  · simp [hy, T.normalizedAbs_zero]
  · have h := T.normalizedAbs_mul (x / y) y
    rw [div_mul_cancel₀ x hy] at h
    rw [h, mul_div_cancel_right₀ _ (T.normalizedAbs_pos hy).ne']

/-- An element `1 + v` with `|v| < 1` and `|v| ≤ q^(-k)` is a principal unit of level `k`. -/
theorem one_add_mem_principalUnits {k : ℕ} {v : K.Carrier} (hv1 : T.normalizedAbs v < 1)
    (hvk : T.normalizedAbs v ≤ (T.residueCardinality : ℝ) ^ (-(k : ℤ))) (h : 1 + v ≠ 0) :
    Units.mk0 (1 + v) h ∈ T.principalUnits k := by
  have hq : (1 : ℝ) < T.residueCardinality := by exact_mod_cast T.residueCardinality_gt_one
  rw [T.mem_principalUnits]
  constructor
  · have habs : T.normalizedAbs (1 + v) = 1 := by
      rw [normalizedAbs_add_eq_of_lt T (by rwa [T.normalizedAbs_one]), T.normalizedAbs_one]
    rw [T.normalizedAbs_of_ne_zero h,
      zpow_eq_one_iff_right₀ (by linarith) hq.ne', neg_eq_zero] at habs
    simp only [Units.val_mk0]
    rw [LocalFactor.PadicAbelian.discreteValuation_eq_exp_neg_ord T h, habs, neg_zero,
      WithZero.exp_zero]
  · simp only [Units.val_mk0, add_sub_cancel_left]
    by_cases hv : v = 0
    · simp [hv]
    · rw [LocalFactor.PadicAbelian.discreteValuation_eq_exp_neg_ord T hv, WithZero.exp_le_exp,
        neg_le_neg_iff]
      rw [T.normalizedAbs_of_ne_zero hv, zpow_le_zpow_iff_right₀ hq] at hvk
      omega

theorem characterExtension_mul (χ : @Quasicharacter K.Carrier _ T.topology) (x y : K.Carrier) :
    LocalFactor.PadicAbelian.characterExtension T χ (x * y) =
      LocalFactor.PadicAbelian.characterExtension T χ x *
        LocalFactor.PadicAbelian.characterExtension T χ y := by
  by_cases hx : x = 0
  · simp [hx, LocalFactor.PadicAbelian.characterExtension]
  · have h := LocalFactor.PadicAbelian.characterExtension_mul_unit T χ (Units.mk0 x hx) y
    rw [Units.val_mk0] at h
    rw [h, ← LocalFactor.PadicAbelian.characterExtension_unit T χ (Units.mk0 x hx),
      Units.val_mk0]

end Field

section FieldMeasure

variable {q : ℕ} [Fact q.Prime] {K : PadicField.{u} q}

/-- Change of variables under multiplication by a nonzero scalar. -/
theorem integral_comp_mul_left (T : K.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := borel K.Carrier
    ∀ (μ : AdditiveHaarMeasure K.Carrier) (a : K.Carrier), a ≠ 0 → ∀ G : K.Carrier → ℂ,
      ∫ y, G (a * y) ∂μ.measure = ((T.normalizedAbs a)⁻¹ : ℂ) * ∫ y, G y ∂μ.measure := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel K.Carrier
  have : BorelSpace K.Carrier := ⟨rfl⟩
  intro μ a ha G
  have hemb : MeasurableEmbedding (fun y : K.Carrier => a * y) :=
    (Homeomorph.mulLeft₀ a ha).measurableEmbedding
  have hscale := padicScalarHaarScaling K T μ.measure (Units.mk0 a ha)
  simp only [Units.val_mk0] at hscale
  rw [← hemb.integral_map, hscale, integral_smul_nnreal_measure, NNReal.smul_def,
    Complex.real_smul]
  congr 1
  simp

/-- A bounded measurable function is integrable on a measurable subset of a closed ball. -/
theorem integrable_indicator_of_subset_ball (T : K.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := borel K.Carrier
    ∀ (μ : AdditiveHaarMeasure K.Carrier) (R : ℝ) (S : Set K.Carrier), MeasurableSet S →
      S ⊆ {y | T.normalizedAbs y ≤ R} → ∀ g : K.Carrier → ℂ,
      AEStronglyMeasurable g μ.measure → (∀ y, ‖g y‖ ≤ 1) →
      Integrable (S.indicator g) μ.measure := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel K.Carrier
  have : BorelSpace K.Carrier := ⟨rfl⟩
  intro μ R S hS hSR g hg hb
  rw [integrable_indicator_iff hS]
  refine Measure.integrableOn_of_bounded (M := 1) ?_ hg (Filter.Eventually.of_forall hb)
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hSR)
    (Whittaker.JPSDilationAssembly.isCompact_le T R).measure_lt_top)

/-- **The Gauss integral of a quadratic sign over balls.** For a sign `η` there are a
constant `J` and a radius `R₀ > 0` such that for every `a ≠ 0` and every `ρ` with
`R₀ ≤ ρ |a|`,
`∫_{|y| ≤ ρ} ψ(a y) dy + ∫_{|y| ≤ ρ} η(y) ψ(a y) dy = η(a) |a|⁻¹ J`. -/
theorem gauss_F (T : K.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := borel K.Carrier
    ∀ (η : Quasicharacter K.Carrier) (ψ : UnitaryAdditiveCharacter K.Carrier)
      (μ : AdditiveHaarMeasure K.Carrier), (∀ a, η a ^ 2 = 1) →
      ∃ J : ℂ, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ a : K.Carrier, a ≠ 0 → ∀ ρ : ℝ,
        R₀ ≤ ρ * T.normalizedAbs a →
        (∫ y, {y | T.normalizedAbs y ≤ ρ}.indicator (fun y => ψ.complex (a * y)) y
            ∂μ.measure) +
          ∫ y, LocalFactor.PadicAbelian.characterExtension T η y *
            {y | T.normalizedAbs y ≤ ρ}.indicator (fun y => ψ.complex (a * y)) y ∂μ.measure =
        LocalFactor.PadicAbelian.characterExtension T η a * ((T.normalizedAbs a)⁻¹ : ℂ) *
          J := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel K.Carrier
  have : BorelSpace K.Carrier := ⟨rfl⟩
  intro η ψ μ hη
  classical
  set e := LocalFactor.PadicAbelian.characterExtension T η with he_def
  have hq : (1 : ℝ) < T.residueCardinality := by exact_mod_cast T.residueCardinality_gt_one
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, ψ.complex y₀ ≠ 1 := by
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    exact ψ.nontrivial (DFunLike.ext _ _ fun x =>
      (Circle.ext (by simpa using hcon x)).trans (AddChar.one_apply x).symm)
  have hy₀0 : y₀ ≠ 0 := by
    rintro rfl
    exact hy₀ (AddChar.map_zero_eq_one _)
  set k := T.multiplicativeConductor η
  set R₀ : ℝ := (T.residueCardinality : ℝ) ^ (k : ℤ) * T.normalizedAbs y₀ with hR₀
  have hqk : (1 : ℝ) ≤ (T.residueCardinality : ℝ) ^ (k : ℤ) :=
    one_le_zpow₀ hq.le (by positivity)
  have hR₀pos : 0 < R₀ := mul_pos (zpow_pos (by linarith) _) (T.normalizedAbs_pos hy₀0)
  have hy₀R₀ : T.normalizedAbs y₀ ≤ R₀ :=
    le_mul_of_one_le_left (T.normalizedAbs_nonneg _) hqk
  set g : K.Carrier → ℂ := fun y => e y * ψ.complex y with hg_def
  have hgm : Measurable g :=
    (measurable_characterExtension T η).mul ψ.continuous_complex.measurable
  have hgb : ∀ y, ‖g y‖ ≤ 1 := by
    intro y
    have h1 := norm_characterExtension_sign_le T η hη y
    simp only [g, norm_mul, UnitaryAdditiveCharacter.complex_apply, Circle.norm_coe, mul_one]
    exact h1
  have hBm : ∀ R : ℝ, MeasurableSet {y : K.Carrier | T.normalizedAbs y ≤ R} := fun R =>
    (isClosed_le T.continuous_normalizedAbs continuous_const).measurableSet
  set J := ∫ y, {y : K.Carrier | T.normalizedAbs y ≤ R₀}.indicator g y ∂μ.measure with hJ
  have hstab : ∀ R, R₀ ≤ R →
      ∫ y, {y : K.Carrier | T.normalizedAbs y ≤ R}.indicator g y ∂μ.measure = J := by
    intro R hR
    let A : Set K.Carrier := {y | R₀ < T.normalizedAbs y ∧ T.normalizedAbs y ≤ R}
    have hAm : MeasurableSet A :=
      (measurableSet_lt measurable_const T.continuous_normalizedAbs.measurable).inter (hBm R)
    have hsplit : {y : K.Carrier | T.normalizedAbs y ≤ R}.indicator g =
        fun y => {y : K.Carrier | T.normalizedAbs y ≤ R₀}.indicator g y + A.indicator g y := by
      funext y
      by_cases h1 : T.normalizedAbs y ≤ R₀
      · have h3 : y ∉ A := fun h => not_lt.mpr h1 h.1
        rw [Set.indicator_of_mem (show y ∈ {y : K.Carrier | T.normalizedAbs y ≤ R} from
            h1.trans hR), Set.indicator_of_mem (show y ∈ {y : K.Carrier | T.normalizedAbs y ≤ R₀}
            from h1), Set.indicator_of_notMem h3, add_zero]
      · by_cases h2 : T.normalizedAbs y ≤ R
        · have h3 : y ∈ A := ⟨not_le.mp h1, h2⟩
          rw [Set.indicator_of_mem (show y ∈ {y : K.Carrier | T.normalizedAbs y ≤ R} from h2),
            Set.indicator_of_notMem (show y ∉ {y : K.Carrier | T.normalizedAbs y ≤ R₀} from h1),
            Set.indicator_of_mem h3, zero_add]
        · have h3 : y ∉ A := fun h => h2 h.2
          rw [Set.indicator_of_notMem (show y ∉ {y : K.Carrier | T.normalizedAbs y ≤ R} from h2),
            Set.indicator_of_notMem (show y ∉ {y : K.Carrier | T.normalizedAbs y ≤ R₀} from h1),
            Set.indicator_of_notMem h3, add_zero]
    have hA0 : ∫ y, A.indicator g y ∂μ.measure = 0 := by
      refine integral_indicator_eq_zero_of_add μ.measure A g y₀ (ψ.complex y₀) ?_ ?_ hy₀
      · intro x
        constructor
        · rintro ⟨h1, h2⟩
          have hlt : T.normalizedAbs (-y₀) < T.normalizedAbs (x + y₀) := by
            rw [normalizedAbs_neg]
            linarith
          have h3 := normalizedAbs_add_eq_of_lt T hlt
          rw [add_neg_cancel_right] at h3
          exact ⟨h3 ▸ h1, h3 ▸ h2⟩
        · rintro ⟨h1, h2⟩
          have h3 := normalizedAbs_add_eq_of_lt T (y := y₀) (lt_of_le_of_lt hy₀R₀ h1)
          exact ⟨h3.symm ▸ h1, h3.symm ▸ h2⟩
      · rintro x ⟨h1, -⟩
        have hxpos : 0 < T.normalizedAbs x := lt_trans hR₀pos h1
        have hx0 : x ≠ 0 := fun h => by rw [h, T.normalizedAbs_zero] at hxpos; exact lt_irrefl _ hxpos
        have hlt : T.normalizedAbs y₀ < T.normalizedAbs x := lt_of_le_of_lt hy₀R₀ h1
        have hv1 : T.normalizedAbs (y₀ / x) < 1 := by
          rw [normalizedAbs_div, div_lt_one hxpos]
          exact hlt
        have hvk : T.normalizedAbs (y₀ / x) ≤ (T.residueCardinality : ℝ) ^ (-(k : ℤ)) := by
          rw [normalizedAbs_div, div_le_iff₀ hxpos, zpow_neg]
          have hqk0 : 0 < (T.residueCardinality : ℝ) ^ (k : ℤ) := zpow_pos (by linarith) _
          rw [← div_eq_inv_mul, le_div_iff₀ hqk0, mul_comm]
          exact h1.le
        have hu0 : 1 + y₀ / x ≠ 0 := by
          intro h
          have h' : y₀ / x = -1 := by linear_combination h
          rw [h', normalizedAbs_neg, T.normalizedAbs_one] at hv1
          exact lt_irrefl _ hv1
        have hmem := one_add_mem_principalUnits T hv1 hvk hu0
        have hη1 : η (Units.mk0 (1 + y₀ / x) hu0) = 1 :=
          T.multiplicativeConductor_spec η _ hmem
        have hv : x + y₀ = x * (1 + y₀ / x) := by field_simp
        have he : e (x + y₀) = e x := by
          rw [hv, he_def, characterExtension_mul T η, ← Units.val_mk0 hu0,
            LocalFactor.PadicAbelian.characterExtension_unit, hη1, Units.val_one, mul_one]
        simp only [g, he, AddChar.map_add_eq_mul]
        ring
    have hint1 : Integrable ({y : K.Carrier | T.normalizedAbs y ≤ R₀}.indicator g) μ.measure :=
      integrable_indicator_of_subset_ball T μ R₀ _ (hBm R₀) subset_rfl g
        hgm.aestronglyMeasurable hgb
    have hint2 : Integrable (A.indicator g) μ.measure :=
      integrable_indicator_of_subset_ball T μ R A hAm (fun y hy => hy.2) g
        hgm.aestronglyMeasurable hgb
    rw [hsplit, integral_add hint1 hint2, hA0, add_zero]
  refine ⟨J, R₀, hR₀pos, fun a ha ρ hρ => ?_⟩
  have hapos := T.normalizedAbs_pos ha
  have hy1 : T.normalizedAbs (y₀ / a) ≤ ρ := by
    rw [normalizedAbs_div, div_le_iff₀ hapos]
    linarith
  have hfirst : ∫ y, {y | T.normalizedAbs y ≤ ρ}.indicator (fun y => ψ.complex (a * y)) y
      ∂μ.measure = 0 := by
    refine integral_indicator_eq_zero_of_add μ.measure _ _ (y₀ / a) (ψ.complex y₀)
      (fun x => add_mem_ball_iff T hy1 x) ?_ hy₀
    intro x _
    simp only [mul_add, mul_div_cancel₀ _ ha, AddChar.map_add_eq_mul]
    ring
  have hea : e a * e a = 1 := by
    have h := congrArg Units.val (hη (Units.mk0 a ha))
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h
    have hea' : e a = (η (Units.mk0 a ha) : ℂ) := by
      rw [he_def, ← LocalFactor.PadicAbelian.characterExtension_unit T η (Units.mk0 a ha),
        Units.val_mk0]
    rw [hea', ← sq, h]
  have hpt : (fun y => e y * {y : K.Carrier | T.normalizedAbs y ≤ ρ}.indicator
      (fun y => ψ.complex (a * y)) y) = fun y => e a *
        {y : K.Carrier | T.normalizedAbs y ≤ ρ * T.normalizedAbs a}.indicator g (a * y) := by
    funext y
    by_cases hy : T.normalizedAbs y ≤ ρ
    · have hy' : T.normalizedAbs (a * y) ≤ ρ * T.normalizedAbs a := by
        rw [T.normalizedAbs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hy hapos.le
      rw [Set.indicator_of_mem (show y ∈ {y : K.Carrier | T.normalizedAbs y ≤ ρ} from hy),
        Set.indicator_of_mem
          (show a * y ∈ {y : K.Carrier | T.normalizedAbs y ≤ ρ * T.normalizedAbs a} from hy')]
      simp only [g, he_def, characterExtension_mul T η]
      rw [← he_def]
      linear_combination (-(e y * ψ.complex (a * y))) * hea
    · have hy' : ¬ T.normalizedAbs (a * y) ≤ ρ * T.normalizedAbs a := by
        rw [T.normalizedAbs_mul, mul_comm]
        intro h
        exact hy (le_of_mul_le_mul_right h hapos)
      rw [Set.indicator_of_notMem (show y ∉ {y : K.Carrier | T.normalizedAbs y ≤ ρ} from hy),
        Set.indicator_of_notMem
          (show a * y ∉ {y : K.Carrier | T.normalizedAbs y ≤ ρ * T.normalizedAbs a} from hy'),
        mul_zero, mul_zero]
  rw [hfirst, zero_add, hpt, integral_const_mul,
    integral_comp_mul_left T μ a ha (fun y => {y : K.Carrier |
      T.normalizedAbs y ≤ ρ * T.normalizedAbs a}.indicator g y), hstab _ hρ]
  ring

end FieldMeasure

section Conjugation

variable (k : Type*) {L : Type*} [Field k] [Field L] [Algebra k L]
  [Algebra.IsQuadraticExtension k L]

/-- The nontrivial conjugation of a quadratic extension, `w ↦ Tr(w) - w`. -/
def quadConj (w : L) : L := algebraMap k L (Algebra.trace k L w) - w

omit [Algebra.IsQuadraticExtension k L] in
theorem algebraMap_trace_eq (w : L) :
    algebraMap k L (Algebra.trace k L w) = w + quadConj k w := by
  simp only [quadConj]
  ring

theorem algebraMap_norm_eq (z : L) :
    algebraMap k L (Algebra.norm k z) = z * quadConj k z := by
  have h := Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm k z
  rw [Algebra.smul_def] at h
  simp only [quadConj]
  linear_combination h

omit [Algebra.IsQuadraticExtension k L] in
theorem quadConj_zero : quadConj k (0 : L) = 0 := by
  simp [quadConj]

omit [Algebra.IsQuadraticExtension k L] in
theorem quadConj_add (x y : L) : quadConj k (x + y) = quadConj k x + quadConj k y := by
  simp only [quadConj, map_add]
  ring

theorem quadConj_algebraMap (c : k) : quadConj k (algebraMap k L c) = algebraMap k L c := by
  simp only [quadConj, Algebra.trace_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two,
    nsmul_eq_mul, Nat.cast_ofNat, map_mul, map_ofNat]
  ring

theorem quadConj_quadConj (w : L) : quadConj k (quadConj k w) = w := by
  have h : Algebra.trace k L (quadConj k w) = Algebra.trace k L w := by
    simp only [quadConj, map_sub, Algebra.trace_algebraMap,
      Algebra.IsQuadraticExtension.finrank_eq_two, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  simp only [quadConj] at h ⊢
  rw [h]
  ring

theorem quadConj_mul (x y : L) : quadConj k (x * y) = quadConj k x * quadConj k y := by
  by_cases hx : x = 0
  · simp [hx, quadConj_zero]
  by_cases hy : y = 0
  · simp [hy, quadConj_zero]
  have h := algebraMap_norm_eq k (x * y)
  rw [map_mul, map_mul, algebraMap_norm_eq, algebraMap_norm_eq] at h
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  apply mul_left_cancel₀ hxy
  linear_combination -h

theorem quadConj_div_algebraMap (x : L) (c : k) :
    quadConj k (x / algebraMap k L c) = quadConj k x / algebraMap k L c := by
  rw [div_eq_mul_inv, ← map_inv₀, quadConj_mul, quadConj_algebraMap, map_inv₀, ← div_eq_mul_inv]

theorem norm_quadConj (w : L) : Algebra.norm k (quadConj k w) = Algebra.norm k w := by
  apply (algebraMap k L).injective
  rw [algebraMap_norm_eq, algebraMap_norm_eq, quadConj_quadConj]
  ring

/-- **Completing the square** in a quadratic extension: for `a ≠ 0`,
`Tr(z w) + a N(z) = a N(z + w̄ / a) - N(w) / a`. -/
theorem trace_add_norm_eq (a : k) (ha : a ≠ 0) (z w : L) :
    Algebra.trace k L (z * w) + a * Algebra.norm k z =
      a * Algebra.norm k (z + quadConj k w / algebraMap k L a) - Algebra.norm k w / a := by
  apply (algebraMap k L).injective
  have hA : algebraMap k L a ≠ 0 := (map_ne_zero _).mpr ha
  simp only [map_add, map_sub, map_mul, map_div₀, algebraMap_norm_eq, algebraMap_trace_eq,
    quadConj_add, quadConj_mul, quadConj_div_algebraMap, quadConj_quadConj]
  field_simp
  ring

end Conjugation

section Extension

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : PadicField.{v} p}
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [Algebra.IsQuadraticExtension F.Carrier E.Carrier]

/-- **The quadratic Gauss integral along the norm.** There are a constant `c` and a radius
`R₀ > 0` such that for `a ∈ Fˣ`, `w ∈ E` and every radius `ρ` with `R₀ ≤ ρ |a|` and
`|w|_E ≤ ρ |a|²`,
`∫_{|z|_E ≤ ρ} ψ(Tr(z w) + a N z) dz = c η(a) |a|⁻¹ ψ(-N(w)/a)`. -/
theorem gauss_E (TF : F.TopologicalData) (TE : E.TopologicalData) :
    letI := TF.topology
    letI := TE.topology
    letI := TF.valuativeRel
    letI := TE.valuativeRel
    letI := TF.localField
    letI := TE.localField
    letI : FiniteDimensional F.Carrier E.Carrier :=
      Module.Finite.right (Padic p) F.Carrier E.Carrier
    letI := borel F.Carrier
    letI := borel E.Carrier
    ∀ [IsModuleTopology F.Carrier E.Carrier] (η : Quasicharacter F.Carrier)
      (ψ : UnitaryAdditiveCharacter F.Carrier)
      (_μF : AdditiveHaarMeasure F.Carrier) (μE : AdditiveHaarMeasure E.Carrier),
      IsNormSign E.Carrier η →
      ∃ c : ℂ, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ a : F.Carrier, a ≠ 0 → ∀ (w : E.Carrier) (ρ : ℝ),
        R₀ ≤ ρ * TF.normalizedAbs a → TE.normalizedAbs w ≤ ρ * TF.normalizedAbs a ^ 2 →
        ∫ z, {z : E.Carrier | TE.normalizedAbs z ≤ ρ}.indicator (fun z =>
            ψ.complex (Algebra.trace F.Carrier E.Carrier (z * w) +
              a * Algebra.norm F.Carrier z)) z ∂μE.measure =
          c * LocalFactor.PadicAbelian.characterExtension TF η a *
            ((TF.normalizedAbs a)⁻¹ : ℂ) * ψ.complex (-(Algebra.norm F.Carrier w / a)) := by
  let := TF.topology
  let := TE.topology
  let := TF.valuativeRel
  let := TE.valuativeRel
  let := TF.localField
  let := TE.localField
  let : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  let := borel F.Carrier
  let := borel E.Carrier
  have : BorelSpace F.Carrier := ⟨rfl⟩
  have : BorelSpace E.Carrier := ⟨rfl⟩
  intro _ η ψ μF μE hη
  obtain ⟨r, -, hr⟩ := integral_comp_norm TF TE η μF μE hη
  obtain ⟨J, R₀, hR₀, hJ⟩ := gauss_F TF η ψ μF hη.2.1
  refine ⟨(r : ℂ) / 2 * J, R₀, hR₀, fun a ha w ρ hρ hw => ?_⟩
  set N := (Algebra.norm F.Carrier : E.Carrier →* F.Carrier) with hN_def
  have hapos := TF.normalizedAbs_pos ha
  set y : E.Carrier := quadConj F.Carrier w / algebraMap F.Carrier E.Carrier a with hy_def
  have hAa : TE.normalizedAbs (algebraMap F.Carrier E.Carrier a) = TF.normalizedAbs a ^ 2 := by
    rw [← normalizedAbs_relative_norm F E TF TE, Algebra.norm_algebraMap,
      Algebra.IsQuadraticExtension.finrank_eq_two, pow_two, TF.normalizedAbs_mul, pow_two]
  have hyρ : TE.normalizedAbs y ≤ ρ := by
    rw [hy_def, normalizedAbs_div, hAa, ← normalizedAbs_relative_norm F E TF TE,
      norm_quadConj, normalizedAbs_relative_norm F E TF TE, div_le_iff₀ (by positivity)]
    exact hw
  -- complete the square
  have hsq : ∀ z : E.Carrier, ψ.complex (Algebra.trace F.Carrier E.Carrier (z * w) +
      a * Algebra.norm F.Carrier z) = ψ.complex (-(Algebra.norm F.Carrier w / a)) *
        ψ.complex (a * Algebra.norm F.Carrier (z + y)) := by
    intro z
    rw [trace_add_norm_eq F.Carrier a ha z w, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm]
  set D := {z : E.Carrier | TE.normalizedAbs z ≤ ρ}
  set H : E.Carrier → ℂ := D.indicator (fun z => ψ.complex (a * Algebra.norm F.Carrier z))
  have hpt : (fun z => D.indicator (fun z => ψ.complex (Algebra.trace F.Carrier E.Carrier (z * w) +
      a * Algebra.norm F.Carrier z)) z) = fun z =>
        ψ.complex (-(Algebra.norm F.Carrier w / a)) * H (z + y) := by
    funext z
    by_cases hz : z ∈ D
    · have hz' : z + y ∈ D := (add_mem_ball_iff TE hyρ z).2 hz
      simp only [H, Set.indicator_of_mem hz, Set.indicator_of_mem hz', hsq]
    · have hz' : z + y ∉ D := fun h => hz ((add_mem_ball_iff TE hyρ z).1 h)
      simp only [H, Set.indicator_of_notMem hz, Set.indicator_of_notMem hz', mul_zero]
  set G : F.Carrier → ℂ := {x : F.Carrier | TF.normalizedAbs x ≤ ρ}.indicator
    (fun x => ψ.complex (a * x))
  have hHG : ∀ z, H z = G (Algebra.norm F.Carrier z) := by
    intro z
    by_cases hz : z ∈ D
    · have hz' : Algebra.norm F.Carrier z ∈ {x : F.Carrier | TF.normalizedAbs x ≤ ρ} := by
        show TF.normalizedAbs _ ≤ ρ
        rw [normalizedAbs_relative_norm F E TF TE]
        exact hz
      simp only [H, G, Set.indicator_of_mem hz, Set.indicator_of_mem hz']
    · have hz' : Algebra.norm F.Carrier z ∉ {x : F.Carrier | TF.normalizedAbs x ≤ ρ} := by
        intro h
        apply hz
        show TE.normalizedAbs z ≤ ρ
        rw [← normalizedAbs_relative_norm F E TF TE]
        exact h
      simp only [H, G, Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
  have hGint : Integrable G μF.measure :=
    integrable_indicator_of_subset_ball TF μF ρ _
      (isClosed_le TF.continuous_normalizedAbs continuous_const).measurableSet subset_rfl _
      ((ψ.continuous_complex.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (fun x => by simp)
  rw [hpt, integral_const_mul, integral_add_right_eq_self (μ := μE.measure) H y]
  simp_rw [hHG]
  rw [hr G hGint, hJ a ha ρ hρ]
  ring

end Extension

end Langlands.Endoscopy.SU21.NormInduction
