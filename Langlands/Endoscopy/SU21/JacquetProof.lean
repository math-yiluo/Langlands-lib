import Langlands.Endoscopy.SU21.Jacquet
import Langlands.Endoscopy.SU21.TraceMeasureProof
import Langlands.BaseChange.WeylHaarScaling
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OppositeUnipotentDisplacement
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof

/-! # Convergence of the rank-one integrals and the reflected transformation law

Proof of `JacquetStatement` (Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §2.7,
p. 60). A smooth section of `I(s, χ, μ)` is bounded on the translated open cell by
`max(1, |ρ|)^{-(Re s + 1)}`, where `ρ = b σ(b)/2 + c` is the pivot of `n(b, c)`; the ultrametric
inequality bounds `max(1, |b|)²` and `|2| max(1, |c|)` by `max(1, |ρ|)`, and the resulting
majorants are integrable by a geometric-series estimate on each local field. The intertwining
integral is locally constant, and its transformation law follows from moving `m(a)` through
`w⁻¹ n(x, y)` and two Haar changes of variables.
-/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.GroupScheme.SU3Root Langlands.BaseChange
open Filter Topology
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.SU21

universe u v

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.totallyDisconnectedSpace
  LocalFieldTopology.secondCountableTopology

local notation "𝐍" => LocalField.residueNormalizedAbsoluteValue

section FieldIntegrability

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

omit [MeasurableSpace K] [BorelSpace K] in
private theorem coe_residueAbsoluteNNReal (x : K) : (residueAbsoluteNNReal K x : ℝ) = 𝐍 K x := rfl

omit [MeasurableSpace K] [BorelSpace K] in
private theorem cardinality_gt_one : (1 : ℝ) < (LocalField.residueCardinality K : ℝ) := by
  exact_mod_cast LocalField.residueCardinality_gt_one K

private theorem measurableSet_ball (C : ℝ) : MeasurableSet {x : K | 𝐍 K x ≤ C} :=
  (isClosed_le (Plancherel.continuous_residueNormalizedAbsoluteValue K)
    continuous_const).measurableSet

/-- The ball of radius `q ^ n` has `q ^ n` times the volume of the unit ball. -/
private theorem ball_measure (μ : Measure K) [μ.IsAddHaarMeasure] (n : ℕ) :
    μ {x | 𝐍 K x ≤ (LocalField.residueCardinality K : ℝ) ^ n} =
      ((LocalField.residueCardinality K : ℝ≥0) ^ n : ℝ≥0) • μ {x | 𝐍 K x ≤ 1} := by
  have hq : (0 : ℝ) < LocalField.residueCardinality K := zero_lt_one.trans cardinality_gt_one
  have hϖ : 𝐍 K (LocalField.uniformizer K) = (LocalField.residueCardinality K : ℝ)⁻¹ :=
    LocalField.residueNormalizedAbsoluteValue_of_ord_one K (LocalField.ord_uniformizer K)
  have hne : LocalField.uniformizer K ^ n ≠ 0 := pow_ne_zero _ (LocalField.uniformizer_ne_zero K)
  have hset : {x | 𝐍 K x ≤ (LocalField.residueCardinality K : ℝ) ^ n} =
      (fun y => LocalField.uniformizer K ^ n * y) ⁻¹' {x | 𝐍 K x ≤ 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, map_mul, map_pow, hϖ, inv_pow]
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
  have habs : (residueAbsoluteNNReal K (LocalField.uniformizer K ^ n))⁻¹ =
      (LocalField.residueCardinality K : ℝ≥0) ^ n := by
    apply NNReal.eq
    rw [NNReal.coe_inv, map_pow, NNReal.coe_pow, coe_residueAbsoluteNNReal, hϖ, inv_pow, inv_inv]
    push_cast
    rfl
  rw [hset, ← Measure.map_apply (measurable_const_mul _) (measurableSet_ball 1),
    map_mul_residueAbsolute K μ _ hne, Measure.smul_apply, habs]

omit [MeasurableSpace K] [BorelSpace K] in
/-- The pointwise geometric majorant of `max 1 |x| ^ (-γ)`. -/
private theorem max_rpow_le_tsum {γ : ℝ} (hγ : 0 < γ) (x : K) :
    ENNReal.ofReal (max 1 (𝐍 K x) ^ (-γ)) ≤
      ∑' n : ℕ, {y : K | 𝐍 K y ≤ (LocalField.residueCardinality K : ℝ) ^ n}.indicator
        (fun _ => ENNReal.ofReal ((LocalField.residueCardinality K : ℝ) ^ γ *
          ((LocalField.residueCardinality K : ℝ) ^ (-γ)) ^ n)) x := by
  classical
  set q : ℝ := (LocalField.residueCardinality K : ℝ)
  have hq : 1 < q := cardinality_gt_one
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hex : ∃ n : ℕ, 𝐍 K x ≤ q ^ n :=
    (pow_unbounded_of_one_lt (𝐍 K x) hq).imp fun _ h => h.le
  refine le_trans ?_ (ENNReal.le_tsum (Nat.find hex))
  rw [Set.indicator_of_mem (show x ∈ {y : K | 𝐍 K y ≤ q ^ Nat.find hex} from Nat.find_spec hex)]
  apply ENNReal.ofReal_le_ofReal
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, mul_one]
    calc max 1 (𝐍 K x) ^ (-γ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (le_max_left _ _) (by linarith)
      _ ≤ q ^ γ := Real.one_le_rpow hq.le hγ.le
  · obtain ⟨M, hM⟩ : ∃ M, Nat.find hex = M + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hlt : q ^ M < 𝐍 K x := by
      have := Nat.find_min hex (show M < Nat.find hex by omega)
      exact not_le.mp this
    have hpos' : 0 < q ^ M := pow_pos hq0 M
    calc max 1 (𝐍 K x) ^ (-γ) ≤ (q ^ M) ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos hpos' (hlt.le.trans (le_max_right _ _)) (by linarith)
      _ = q ^ γ * (q ^ (-γ)) ^ (M + 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_natCast (q ^ (-γ)),
            ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
          congr 1
          push_cast
          ring
    rw [hM]

/-- For `γ > 1` the function `max 1 |x| ^ (-γ)` is integrable for any additive Haar measure. -/
theorem integrable_max_one_rpow (μ : Measure K) [μ.IsAddHaarMeasure] {γ : ℝ} (hγ : 1 < γ) :
    Integrable (fun x => max 1 (𝐍 K x) ^ (-γ)) μ := by
  set q : ℝ := (LocalField.residueCardinality K : ℝ)
  have hq : 1 < q := cardinality_gt_one
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hcont : Continuous fun x => max 1 (𝐍 K x) ^ (-γ) :=
    (continuous_const.max (Plancherel.continuous_residueNormalizedAbsoluteValue K)).rpow_const
      fun x => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)]
  set r : ℝ := q ^ (-γ) * q
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have : q ^ (-γ) * q = q ^ (1 - γ) := by
      rw [sub_eq_neg_add, Real.rpow_add hq0, Real.rpow_one]
    rw [show r = q ^ (1 - γ) from this]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hB0 : μ {x : K | 𝐍 K x ≤ 1} < ∞ :=
    (LocalField.isCompact_residueNormalizedAbsoluteValue_le K 1).measure_lt_top
  calc ∫⁻ x, ENNReal.ofReal (max 1 (𝐍 K x) ^ (-γ)) ∂μ
      ≤ ∫⁻ x, ∑' n : ℕ, {y : K | 𝐍 K y ≤ q ^ n}.indicator
          (fun _ => ENNReal.ofReal (q ^ γ * (q ^ (-γ)) ^ n)) x ∂μ :=
        lintegral_mono fun x => max_rpow_le_tsum (by linarith) x
    _ = ∑' n : ℕ, ENNReal.ofReal (q ^ γ * (q ^ (-γ)) ^ n) * μ {y : K | 𝐍 K y ≤ q ^ n} := by
        rw [lintegral_tsum fun n => (measurable_const.indicator (measurableSet_ball _)).aemeasurable]
        congr 1
        funext n
        exact lintegral_indicator_const (measurableSet_ball _) _
    _ = ∑' n : ℕ, ENNReal.ofReal (q ^ γ * r ^ n) * μ {x : K | 𝐍 K x ≤ 1} := by
        congr 1
        funext n
        rw [ball_measure, ENNReal.smul_def, smul_eq_mul, ← mul_assoc, ENNReal.coe_pow,
          ENNReal.coe_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← mul_pow]
    _ = ENNReal.ofReal (∑' n : ℕ, q ^ γ * r ^ n) * μ {x : K | 𝐍 K x ≤ 1} := by
        rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          ((summable_geometric_of_lt_one hr0 hr1).mul_left _)]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB0

/-- Additive Haar change of variables under multiplication by a nonzero scalar. -/
theorem integral_comp_mul_left (μ : Measure K) [μ.IsAddHaarMeasure] {u : K} (hu : u ≠ 0)
    (G : K → ℂ) : ∫ x, G (u * x) ∂μ = ((𝐍 K u)⁻¹ : ℝ) * ∫ x, G x ∂μ := by
  have hemb : MeasurableEmbedding (fun y : K => u * y) :=
    (Homeomorph.mulLeft₀ u hu).measurableEmbedding
  rw [← hemb.integral_map, map_mul_residueAbsolute K μ u hu, integral_smul_nnreal_measure,
    NNReal.smul_def, Complex.real_smul, NNReal.coe_inv, coe_residueAbsoluteNNReal]

end FieldIntegrability

section Algebraic

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E]

local notation "σ" => conjugation F E

private theorem pivot_add_bar (b : E) (c : TraceZero F E) :
    pivot b c + σ (pivot b c) = b * σ b :=
  (parameter b c).equation

private theorem pivot_sub_bar (b : E) (c : TraceZero F E) :
    pivot b c - σ (pivot b c) = 2 * c.val := by
  simp only [pivot, map_add, map_div₀, map_mul, map_ofNat, conjugation_involutive F E b,
    bar_traceZero]
  ring

end Algebraic

section Quadratic

variable {F : Type u} {E : Type v}
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]

local notation "σ" => conjugation F E

omit [CharZero F] [CharZero E] [Algebra.IsSeparable F E] in
private theorem abs_algebraMap (t : F) : 𝐍 E (algebraMap F E t) = 𝐍 F t ^ 2 := by
  rw [← TwistedLocalDescent.residueNormalizedAbsoluteValue_norm (F := F), Algebra.norm_algebraMap,
    Algebra.IsQuadraticExtension.finrank_eq_two, map_pow]

omit [CharZero F] [CharZero E] in
/-- The Galois conjugation preserves the normalized absolute value. -/
theorem abs_conjugation (x : E) : 𝐍 E (σ x) = 𝐍 E x := by
  rw [← TwistedLocalDescent.residueNormalizedAbsoluteValue_norm (F := F),
    ← TwistedLocalDescent.residueNormalizedAbsoluteValue_norm (F := F) x,
    Algebra.norm_eq_of_algEquiv]

omit [CharZero F] [CharZero E] [Algebra.IsSeparable F E] [FiniteDimensional F E]
  [IsModuleTopology F E] [Algebra.IsQuadraticExtension F E] in
private theorem abs_two_le_one : 𝐍 E 2 ≤ 1 := by
  have h := LocalField.residueNormalizedAbsoluteValue_add_le_max E 1 1
  rwa [one_add_one_eq_two, map_one, max_self] at h

omit [CharZero F] [Algebra.IsSeparable F E] [FiniteDimensional F E]
  [IsModuleTopology F E] [Algebra.IsQuadraticExtension F E] in
private theorem abs_two_pos : 0 < 𝐍 E 2 := (AbsoluteValue.pos_iff _).mpr two_ne_zero

omit [CharZero F] in
private theorem abs_sq_le_pivot (b : E) (c : TraceZero F E) : 𝐍 E b ^ 2 ≤ 𝐍 E (pivot b c) := by
  have h := LocalField.residueNormalizedAbsoluteValue_add_le_max E (pivot b c) (σ (pivot b c))
  rw [pivot_add_bar, map_mul, abs_conjugation, abs_conjugation, max_self] at h
  rwa [sq]

omit [CharZero F] in
private theorem abs_two_mul_le_pivot (b : E) (c : TraceZero F E) :
    𝐍 E 2 * 𝐍 E c.val ≤ 𝐍 E (pivot b c) := by
  have h := LocalField.residueNormalizedAbsoluteValue_add_le_max E (pivot b c) (-σ (pivot b c))
  rwa [← sub_eq_add_neg, pivot_sub_bar, map_mul, AbsoluteValue.map_neg, abs_conjugation,
    max_self] at h

omit [CharZero F] in
/-- The central coordinate is controlled by the pivot. -/
theorem line_le_rho (b : E) (c : TraceZero F E) :
    𝐍 E 2 * max 1 (𝐍 E c.val) ≤ max 1 (𝐍 E (pivot b c)) := by
  rw [mul_max_of_nonneg _ _ (AbsoluteValue.nonneg _ _), mul_one]
  exact max_le_max abs_two_le_one (abs_two_mul_le_pivot b c)

omit [CharZero F] in
/-- The first coordinate is controlled by the pivot. -/
theorem sq_le_rho (b : E) (c : TraceZero F E) :
    max 1 (𝐍 E b) ^ 2 ≤ max 1 (𝐍 E (pivot b c)) := by
  rcases le_total (𝐍 E b) 1 with h | h
  · rw [max_eq_left h, one_pow]
    exact le_max_left _ _
  · rw [max_eq_right h]
    exact (abs_sq_le_pivot b c).trans (le_max_right _ _)

omit [FiniteDimensional F E] in
private theorem line_topology' :
    LocallyCompactSpace (TraceZero F E) ∧ SecondCountableTopology (TraceZero F E) := by
  obtain ⟨d, hd, hd'⟩ := exists_ne_zero_add_conjugation_eq_zero F E
  let δ : TraceZero F E := ⟨d, hd'⟩
  let e := lineMapEquiv δ (fun h => hd (congrArg Subtype.val h))
  exact ⟨e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace,
    e.symm.toHomeomorph.secondCountableTopology⟩

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional F E] in
/-- Every additive Haar measure on `E₀` is transported from one on `F` along a line map. -/
private theorem exists_line_transport (dy : Measure (TraceZero F E)) [dy.IsAddHaarMeasure] :
    ∃ (δ : TraceZero F E) (hδ : δ ≠ 0) (ν : Measure F), ν.IsAddHaarMeasure ∧
      dy = ν.map (lineMapEquiv δ hδ) := by
  obtain ⟨d, hd, hd'⟩ := exists_ne_zero_add_conjugation_eq_zero F E
  let δ : TraceZero F E := ⟨d, hd'⟩
  have hδ : δ ≠ 0 := fun h => hd (congrArg Subtype.val h)
  obtain ⟨_, _⟩ := line_topology' (F := F) (E := E)
  let e := lineMapEquiv δ hδ
  refine ⟨δ, hδ, dy.map e.symm, e.symm.isAddHaarMeasure_map dy, ?_⟩
  have h1 : Measurable (lineMapEquiv δ hδ) := (lineMapEquiv δ hδ).continuous.measurable
  have h2 : Measurable e.symm := e.symm.continuous.measurable
  rw [Measure.map_map h1 h2]
  have : (lineMapEquiv δ hδ ∘ e.symm) = id := funext e.apply_symm_apply
  rw [this, Measure.map_id]

/-- For `γ > 1/2` the function `max 1 |y| ^ (-γ)` is integrable on `E₀`. -/
theorem integrable_line (dy : Measure (TraceZero F E)) [dy.IsAddHaarMeasure] {γ : ℝ}
    (hγ : 1 / 2 < γ) : Integrable (fun y : TraceZero F E => max 1 (𝐍 E y.val) ^ (-γ)) dy := by
  obtain ⟨δ, hδ, ν, hν, rfl⟩ := exists_line_transport dy
  have emb : MeasurableEmbedding (lineMapEquiv δ hδ) :=
    (lineMapEquiv δ hδ).toHomeomorph.measurableEmbedding
  rw [emb.integrable_map_iff]
  have hD : 0 < 𝐍 E δ.val := (AbsoluteValue.pos_iff _).mpr (fun h => hδ (Subtype.ext h))
  set m := min 1 (𝐍 E δ.val)
  have hm : 0 < m := lt_min one_pos hD
  have hcont : Continuous fun y : TraceZero F E => max 1 (𝐍 E y.val) ^ (-γ) :=
    (continuous_const.max ((Plancherel.continuous_residueNormalizedAbsoluteValue E).comp
      continuous_subtype_val)).rpow_const
      fun x => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  refine ((integrable_max_one_rpow ν (γ := 2 * γ) (by linarith)).const_mul (m ^ (-γ))).mono'
    (hcont.comp (lineMapEquiv δ hδ).continuous).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have hval : ((lineMapEquiv δ hδ) t).val = algebraMap F E t * δ.val := rfl
  simp only [Function.comp_apply, hval, map_mul, abs_algebraMap]
  set A := 𝐍 F t
  have hA : 0 ≤ A := AbsoluteValue.nonneg _ _
  have hpos : 0 < max 1 A := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hle : m * max 1 A ^ 2 ≤ max 1 (A ^ 2 * 𝐍 E δ.val) := by
    rcases le_total A 1 with h | h
    · rw [max_eq_left h, one_pow, mul_one]
      exact (min_le_left _ _).trans (le_max_left _ _)
    · rw [max_eq_right h, mul_comm]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
        (le_max_right _ _)
  rw [Real.norm_of_nonneg (by positivity)]
  calc max 1 (A ^ 2 * 𝐍 E δ.val) ^ (-γ) ≤ (m * max 1 A ^ 2) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    _ = m ^ (-γ) * max 1 A ^ (-(2 * γ)) := by
        rw [Real.mul_rpow hm.le (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hpos.le]
        congr 2
        push_cast
        ring

omit [FiniteDimensional F E] in
/-- Additive Haar change of variables on `E₀` under multiplication by a nonzero scalar of `F`. -/
theorem integral_comp_lineMap (dy : Measure (TraceZero F E)) [dy.IsAddHaarMeasure] {r : F}
    (hr : r ≠ 0) (G : TraceZero F E → ℂ) :
    ∫ y, G (lineMap y r) ∂dy = ((𝐍 F r)⁻¹ : ℝ) * ∫ y, G y ∂dy := by
  obtain ⟨δ, hδ, ν, hν, rfl⟩ := exists_line_transport dy
  have emb : MeasurableEmbedding (lineMapEquiv δ hδ) :=
    (lineMapEquiv δ hδ).toHomeomorph.measurableEmbedding
  rw [emb.integral_map, emb.integral_map]
  have h : ∀ t, lineMap (lineMapEquiv δ hδ t) r = lineMapEquiv δ hδ (r * t) := fun t => by
    apply Subtype.ext
    change algebraMap F E r * (algebraMap F E t * δ.val) = algebraMap F E (r * t) * δ.val
    rw [map_mul, mul_assoc]
  simp only [h]
  exact integral_comp_mul_left ν hr (fun t => G (lineMapEquiv δ hδ t))

end Quadratic

section Group

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E]

local notation "σ" => conjugation F E
local notation "ι" => fieldInvolution F E
local notation "Mat" => Matrix (Fin 3) (Fin 3) E

private theorem lower_eq_product {K : Type v} [Field K] (x u a d : K)
    (ha : a ≠ 0) (hd : d ≠ 0) (h : a + d = x * u) :
    !![1, 0, 0; -u, 1, 0; a, -x, 1] =
      !![d⁻¹, -a⁻¹ * x, 1; 0, a⁻¹ * d, -u; 0, 0, a] * gram K *
        !![1, -x / a, a⁻¹; 0, 1, -u / d; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> first | ring1 | linear_combination h | linear_combination -h

private theorem central_coordinate (y : TraceZero F E) (a : Eˣ) :
    (skewPart F (-y.val / ((a : E) * σ (a : E)))).val =
      -y.val / ((a : E) * σ (a : E)) := by
  simp only [skewPart, map_div₀, map_neg, bar_traceZero, neg_neg, map_mul,
    conjugation_involutive F E (a : E)]
  rw [mul_comm (σ (a : E))]
  ring

private theorem bar_pivot (x : E) (y : TraceZero F E) (a : Eˣ) (ha : (a : E) = pivot x y) :
    σ (a : E) = x * σ x / 2 - y.val := by
  rw [ha, pivot, map_add, map_div₀, map_mul, map_ofNat, conjugation_involutive F E x,
    bar_traceZero]
  ring

private theorem upper_factor (x : E) (y : TraceZero F E) (a : Eˣ) (ha : (a : E) = pivot x y) :
    ((m F E (barUnit ι a)⁻¹ * n (-x * σ (a : E) / (a : E)) (-y)).val : Mat) =
      !![(σ (a : E))⁻¹, -(a : E)⁻¹ * x, 1;
        0, (a : E)⁻¹ * σ (a : E), -σ x; 0, 0, (a : E)] := by
  have hd : σ (a : E) ≠ 0 := (barUnit ι a).ne_zero
  have hb : σ (-x * σ (a : E) / (a : E)) = -σ x * (a : E) / σ (a : E) := by
    rw [map_div₀, map_mul, map_neg, conjugation_involutive F E (a : E)]
  have hp : pivot (-x * σ (a : E) / (a : E)) (-y) = σ (a : E) := by
    rw [pivot, hb, AddSubgroup.coe_neg]
    apply Eq.trans _ (bar_pivot x y a ha).symm
    field_simp
    ring
  change (diagonal ι (barUnit ι a)⁻¹ : Mat) *
    ((n (-x * σ (a : E) / (a : E)) (-y)).val : Mat) = _
  rw [diagonal_val, n_entries, hp, hb]
  simp only [map_inv, barUnit_barUnit, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    barUnit_val, fieldInvolution_bar]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp

private theorem right_pivot (x : E) (y : TraceZero F E) (a : Eˣ) (ha : (a : E) = pivot x y) :
    pivot (-x / (a : E)) (skewPart F (-y.val / ((a : E) * σ (a : E)))) = (a : E)⁻¹ := by
  have hd : σ (a : E) ≠ 0 := (barUnit ι a).ne_zero
  rw [pivot, central_coordinate, map_div₀, map_neg]
  field_simp
  linear_combination -2 * bar_pivot x y a ha

private theorem factorization (x : E) (y : TraceZero F E) (a : Eˣ) (ha : (a : E) = pivot x y) :
    (w F E)⁻¹ * n x y * (w F E)⁻¹ =
      m F E (barUnit ι a)⁻¹ * n (-x * σ (a : E) / (a : E)) (-y) * (w F E)⁻¹ *
        n (-x / (a : E)) (skewPart F (-y.val / ((a : E) * σ (a : E)))) := by
  apply Subtype.ext
  apply Units.ext
  change (oppositeEmbedding ι (parameter x y) : Mat) =
    ((m F E (barUnit ι a)⁻¹ * n (-x * σ (a : E) / (a : E)) (-y)).val : Mat) * gram E *
      ((n (-x / (a : E)) (skewPart F (-y.val / ((a : E) * σ (a : E))))).val : Mat)
  rw [oppositeEmbedding_val, upper_factor x y a ha, n_entries, right_pivot x y a ha,
    map_div₀, map_neg]
  change !![1, 0, 0; -σ x, 1, 0; pivot x y, -x, 1] = _
  rw [← ha]
  apply lower_eq_product x (σ x) (a : E) (σ (a : E)) a.ne_zero (barUnit ι a).ne_zero
  rw [ha]
  exact (parameter x y).equation

omit [CharZero E] in
private theorem winv_mul_winv : (w F E)⁻¹ * (w F E)⁻¹ = 1 := by
  nth_rewrite 1 [← w_inv F E]
  exact inv_mul_cancel _

/-- The translate of the open cell by `w⁻¹ n(x, y)`, with pivot a unit. -/
theorem cell_factor (x : E) (y : TraceZero F E) (A : Eˣ) (hA : (A : E) = pivot x y)
    (g : group F E) :
    (w F E)⁻¹ * n x y * g = m F E (barUnit ι A)⁻¹ * n (-x * σ (A : E) / (A : E)) (-y) *
      ((w F E)⁻¹ * n (-x / (A : E)) (skewPart F (-y.val / ((A : E) * σ (A : E)))) *
        (w F E)⁻¹ * g) := by
  calc (w F E)⁻¹ * n x y * g = (w F E)⁻¹ * n x y * (w F E)⁻¹ * ((w F E)⁻¹ * g) := by
        rw [mul_assoc _ (w F E)⁻¹, ← mul_assoc (w F E)⁻¹ (w F E)⁻¹, winv_mul_winv, one_mul]
    _ = _ := by
        rw [factorization x y A hA]
        simp only [mul_assoc]

theorem n_zero : n (0 : E) (0 : TraceZero F E) = 1 := by
  apply Subtype.ext
  apply Units.ext
  change ((n (0 : E) (0 : TraceZero F E)).val : Mat) = 1
  rw [n_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pivot]

theorem n_inv (b : E) (c : TraceZero F E) : (n b c)⁻¹ = n (-b) (-c) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [n_mul, add_neg_cancel]
  have h : c + -c + skew F b (-b) = 0 := by
    apply Subtype.ext
    simp only [skew, map_neg, AddSubgroup.coe_add, AddSubgroup.coe_neg, ZeroMemClass.coe_zero]
    ring
  rw [h, n_zero]

omit [CharZero E] in
/-- Conjugating the torus by the Weyl element. -/
theorem w_mul_m (a : Eˣ) : (w F E)⁻¹ * m F E a = m F E (barUnit ι a)⁻¹ * (w F E)⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  change gram E * (diagonal ι a : Mat) = (diagonal ι (barUnit ι a)⁻¹ : Mat) * gram E
  rw [diagonal_val, diagonal_val]
  simp only [map_inv, barUnit_barUnit, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    barUnit_val, fieldInvolution_bar]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]

/-- Moving the torus past the unipotent radical. -/
theorem n_mul_m (x : E) (y : TraceZero F E) (a : Eˣ) (r : F)
    (hr : algebraMap F E r * ((a : E) * σ (a : E)) = 1) :
    n x y * m F E a = m F E a * n (σ (a : E) / (a : E) ^ 2 * x) (lineMap y r) := by
  have ha : (a : E) ≠ 0 := a.ne_zero
  have hb : σ (a : E) ≠ 0 := (barUnit ι a).ne_zero
  have hr' : algebraMap F E r = ((a : E) * σ (a : E))⁻¹ := eq_inv_of_mul_eq_one_left hr
  apply Subtype.ext
  apply Units.ext
  change ((n x y).val : Mat) * (diagonal ι a : Mat) =
    (diagonal ι a : Mat) * ((n (σ (a : E) / (a : E) ^ 2 * x) (lineMap y r)).val : Mat)
  rw [n_entries, n_entries, diagonal_val]
  have hl : (lineMap y r).val = ((a : E) * σ (a : E))⁻¹ * y.val := by
    change algebraMap F E r * y.val = _
    rw [hr']
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, barUnit_val, fieldInvolution_bar, pivot, hl,
    map_div₀, map_mul, map_pow, conjugation_involutive F E (a : E)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp

end Group

section Smooth

/-- A locally constant function is uniformly right-invariant on a compact set. -/
theorem eventually_mul_right_eq {G X : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {f : G → X} (hf : IsLocallyConstant f) {C : Set G} (hC : IsCompact C) :
    ∀ᶠ k in 𝓝 (1 : G), ∀ h ∈ C, f (h * k) = f h := by
  refine hC.eventually_forall_of_forall_eventually fun h _ => ?_
  have hc : ContinuousAt (fun z : G × G => z.2 * z.1) ((1 : G), h) :=
    (continuous_snd.mul continuous_fst).continuousAt
  have h1 : ∀ᶠ z : G × G in 𝓝 ((1 : G), h), f (z.2 * z.1) = f (h * 1) :=
    Filter.Tendsto.eventually hc ((IsLocallyConstant.iff_eventually_eq f).mp hf (h * 1))
  have hc' : ContinuousAt (fun z : G × G => z.2) ((1 : G), h) := continuous_snd.continuousAt
  have h2 : ∀ᶠ z : G × G in 𝓝 ((1 : G), h), f z.2 = f h :=
    Filter.Tendsto.eventually hc' ((IsLocallyConstant.iff_eventually_eq f).mp hf h)
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hz2, mul_one]

end Smooth

section Analysis

variable {F : Type u} {E : Type v}
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]

local notation "σ" => conjugation F E
local notation "ι" => fieldInvolution F E
local notation "Mat" => Matrix (Fin 3) (Fin 3) E

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero E]
  [FiniteDimensional F E] in
private theorem continuous_conj : Continuous (σ) :=
  IsModuleTopology.continuous_of_linearMap (conjugation F E).toLinearEquiv.toLinearMap

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E] in
private theorem continuous_n_val :
    Continuous fun p : E × TraceZero F E => ((n p.1 p.2).val : Mat) := by
  have h : (fun p : E × TraceZero F E => ((n p.1 p.2).val : Mat)) =
      fun p => !![1, p.1, pivot p.1 p.2; 0, 1, σ p.1; 0, 0, 1] := funext fun p => n_entries _ _
  have hp : Continuous fun p : E × TraceZero F E => pivot p.1 p.2 :=
    ((continuous_fst.mul (continuous_conj.comp continuous_fst)).div_const 2).add
      (continuous_subtype_val.comp continuous_snd)
  rw [h]
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp <;>
    first
    | exact continuous_const
    | exact continuous_fst
    | exact hp
    | exact continuous_conj.comp continuous_fst

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E] in
/-- The unipotent coordinates are continuous. -/
theorem continuous_n : Continuous fun p : E × TraceZero F E => n p.1 p.2 := by
  apply Continuous.subtype_mk
  rw [Units.continuous_iff]
  refine ⟨continuous_n_val, (continuous_n_val.comp continuous_neg).congr fun p => ?_⟩
  show ((n (-p).1 (-p).2).val : Mat) = (((n p.1 p.2)⁻¹ : group F E).val : Mat)
  rw [n_inv]
  rfl

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero E]
  [FiniteDimensional F E] in
private theorem isClosed_traceZero : IsClosed (Parameters.traceZero ι : Set E) := by
  have h : (Parameters.traceZero ι : Set E) = {z | z + σ z = 0} := by
    ext z
    rw [SetLike.mem_coe, Parameters.mem_traceZero, fieldInvolution_bar]
    rfl
  rw [h]
  exact isClosed_eq (continuous_id.add continuous_conj) continuous_const

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero E]
  [FiniteDimensional F E] in
private theorem isCompact_line_ball (R : ℝ) :
    IsCompact {v : TraceZero F E | 𝐍 E v.val ≤ R} :=
  (isClosed_traceZero (F := F)).isClosedEmbedding_subtypeVal.isCompact_preimage
    (LocalField.isCompact_residueNormalizedAbsoluteValue_le E R)

omit [CharZero F] in
/-- Each right translate of the open cell is covered by a fixed compact set, either directly
(small pivot) or after the Bruhat factorization (large pivot). -/
theorem cover (g : group F E) : ∃ C : Set (group F E), IsCompact C ∧ ∀ (x : E) (y : TraceZero F E),
    ((w F E)⁻¹ * n x y * g ∈ C ∧ 𝐍 E (pivot x y) < 1) ∨
    (∃ (t : Eˣ) (b : E) (c : TraceZero F E), ∃ h ∈ C,
      (w F E)⁻¹ * n x y * g = m F E t * n b c * h ∧ 𝐍 E t = (𝐍 E (pivot x y))⁻¹ ∧
        1 ≤ 𝐍 E (pivot x y)) := by
  set B : Set (E × TraceZero F E) :=
    {u : E | 𝐍 E u ≤ 1} ×ˢ {v : TraceZero F E | 𝐍 E v.val ≤ (𝐍 E 2)⁻¹}
  have hB : IsCompact B :=
    (LocalField.isCompact_residueNormalizedAbsoluteValue_le E 1).prod (isCompact_line_ball _)
  have hc0 : Continuous fun p : E × TraceZero F E => (w F E)⁻¹ * n p.1 p.2 * g :=
    (continuous_const.mul continuous_n).mul continuous_const
  have hc1 : Continuous fun p : E × TraceZero F E => (w F E)⁻¹ * n p.1 p.2 * (w F E)⁻¹ * g :=
    ((continuous_const.mul continuous_n).mul continuous_const).mul continuous_const
  have h2 := abs_two_pos (E := E)
  refine ⟨(fun p : E × TraceZero F E => (w F E)⁻¹ * n p.1 p.2 * g) '' B ∪
    (fun p : E × TraceZero F E => (w F E)⁻¹ * n p.1 p.2 * (w F E)⁻¹ * g) '' B,
    (hB.image hc0).union (hB.image hc1), fun x y => ?_⟩
  have hx := abs_sq_le_pivot (F := F) x y
  have hy := abs_two_mul_le_pivot x y
  have hx0 := (𝐍 E).nonneg x
  have hy0 := (𝐍 E).nonneg y.val
  rcases lt_or_ge (𝐍 E (pivot x y)) 1 with h | h
  · refine Or.inl ⟨Or.inl ⟨(x, y), ⟨?_, ?_⟩, rfl⟩, h⟩
    · change 𝐍 E x ≤ 1
      nlinarith
    · change 𝐍 E y.val ≤ (𝐍 E 2)⁻¹
      rw [← one_div, le_div_iff₀ h2]
      nlinarith
  · right
    have ha0 : pivot x y ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      linarith
    set A := Units.mk0 (pivot x y) ha0
    have hA : 𝐍 E (A : E) = 𝐍 E (pivot x y) := rfl
    refine ⟨(barUnit ι A)⁻¹, -x * σ (A : E) / (A : E), -y, _,
      Or.inr ⟨(-x / (A : E), skewPart F (-y.val / ((A : E) * σ (A : E)))), ⟨?_, ?_⟩, rfl⟩,
      cell_factor x y A rfl g, ?_, h⟩
    · change 𝐍 E (-x / (A : E)) ≤ 1
      rw [map_div₀, AbsoluteValue.map_neg, hA, div_le_one (by linarith)]
      nlinarith
    · change 𝐍 E (skewPart F (-y.val / ((A : E) * σ (A : E)))).val ≤ (𝐍 E 2)⁻¹
      rw [central_coordinate, map_div₀, AbsoluteValue.map_neg, map_mul, abs_conjugation, hA,
        div_le_iff₀ (by nlinarith), ← one_div, div_mul_eq_mul_div, one_mul,
        le_div_iff₀ h2]
      nlinarith
    · rw [Units.val_inv_eq_inv_val, map_inv₀, barUnit_val, fieldInvolution_bar, abs_conjugation,
        hA]

omit [CharZero E] in
/-- The modulus of a complex power of the normalized absolute value. -/
theorem norm_absPower (t : Eˣ) (z : ℂ) : ‖TateRecovery.absPower t z‖ = 𝐍 E t ^ z.re := by
  have ht : 0 < 𝐍 E t := (AbsoluteValue.pos_iff _).mpr t.ne_zero
  rw [TateRecovery.absPower, Complex.norm_exp, Real.rpow_def_of_pos ht, Complex.re_mul_ofReal,
    mul_comm]

variable {s : ℂ} {χ : Quasicharacter E} {μ : ContinuousMonoidHom (normOne F E) ℂˣ}

omit [CharZero F] in
/-- The basic estimate `|f(w⁻¹ n(x,y) g)| ≤ M max(1, |pivot|)^{-(Re s + 1)}`. -/
theorem norm_cell_le (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (hμ : ∀ a, ‖(μ a : ℂ)‖ = 1)
    {f : group F E → ℂ} (hf : f ∈ induced s χ μ) (g : group F E) :
    ∃ M, 0 ≤ M ∧ ∀ x y, ‖cell f g x y‖ ≤ M * max 1 (𝐍 E (pivot x y)) ^ (-(s.re + 1)) := by
  obtain ⟨C, hC, hcov⟩ := cover (F := F) g
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hf.1.continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x y => ?_⟩
  rcases hcov x y with ⟨hmem, hlt⟩ | ⟨t, b, c, h, hh, heq, ht, hge⟩
  · rw [max_eq_left hlt.le, Real.one_rpow, mul_one]
    exact (hM _ hmem).trans (le_max_left _ _)
  · have hpos : 0 < 𝐍 E (pivot x y) := lt_of_lt_of_le one_pos hge
    simp only [cell]
    rw [heq, hf.2, norm_mul, norm_mul, norm_mul, hχ, hμ, norm_absPower, ht, max_eq_right hge,
      one_mul, one_mul, Complex.add_re, Complex.one_re, Real.inv_rpow hpos.le,
      ← Real.rpow_neg hpos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM h hh).trans (le_max_left _ _)) (by positivity)

omit [CharZero F] in
/-- The cell integrand is locally constant in `g`, uniformly in the coordinates. -/
theorem eventually_cell_mul_eq {f : group F E → ℂ} (hf : f ∈ induced s χ μ) (g : group F E) :
    ∀ᶠ k in 𝓝 (1 : group F E), ∀ x y, cell f (g * k) x y = cell f g x y := by
  obtain ⟨C, hC, hcov⟩ := cover (F := F) g
  filter_upwards [eventually_mul_right_eq hf.1 hC] with k hk x y
  simp only [cell]
  rcases hcov x y with ⟨hmem, -⟩ | ⟨t, b, c, h, hh, heq, -, -⟩
  · rw [← mul_assoc, hk _ hmem]
  · rw [← mul_assoc, heq, mul_assoc _ h k, hf.2, hf.2, hk h hh]

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E] in
private theorem continuous_cell {f : group F E → ℂ} (hf : f ∈ induced s χ μ) (g : group F E) :
    Continuous (Function.uncurry (cell f g)) :=
  hf.1.continuous.comp ((continuous_const.mul continuous_n).mul continuous_const)

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]

/-- Convergence of the inner integral for `Re s > -1/2`. -/
theorem integrable_cell_line (dy : Measure (TraceZero F E)) [dy.IsAddHaarMeasure]
    (hs : -1 / 2 < s.re) (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (hμ : ∀ a, ‖(μ a : ℂ)‖ = 1)
    {f : group F E → ℂ} (hf : f ∈ induced s χ μ) (g : group F E) (b : E) :
    Integrable (cell f g b) dy := by
  obtain ⟨M, hM0, hM⟩ := norm_cell_le hχ hμ hf g
  have hγ : 1 / 2 < s.re + 1 := by linarith
  have h2 := abs_two_pos (E := E)
  refine ((integrable_line dy hγ).const_mul (M * 𝐍 E 2 ^ (-(s.re + 1)))).mono'
    ((continuous_cell hf g).comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun c => ?_)
  calc ‖cell f g b c‖ ≤ M * max 1 (𝐍 E (pivot b c)) ^ (-(s.re + 1)) := hM b c
    _ ≤ M * (𝐍 E 2 * max 1 (𝐍 E c.val)) ^ (-(s.re + 1)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
          (mul_pos h2 (lt_of_lt_of_le one_pos (le_max_left _ _))) (line_le_rho b c)
          (by linarith)) hM0
    _ = M * 𝐍 E 2 ^ (-(s.re + 1)) * max 1 (𝐍 E c.val) ^ (-(s.re + 1)) := by
        rw [Real.mul_rpow h2.le (le_trans zero_le_one (le_max_left _ _)), mul_assoc]

/-- Convergence of the double integral for `Re s > 0`. -/
theorem integrable_cell_prod (dx : Measure E) [dx.IsAddHaarMeasure]
    (dy : Measure (TraceZero F E)) [dy.IsAddHaarMeasure]
    (hs : 0 < s.re) (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (hμ : ∀ a, ‖(μ a : ℂ)‖ = 1)
    {f : group F E → ℂ} (hf : f ∈ induced s χ μ) (g : group F E) :
    Integrable (Function.uncurry (cell f g)) (dx.prod dy) := by
  obtain ⟨M, hM0, hM⟩ := norm_cell_le hχ hμ hf g
  set γ := (s.re + 1) / 2 with hγdef
  have h1 : 1 < 2 * γ := by rw [hγdef]; linarith
  have h2' : 1 / 2 < γ := by rw [hγdef]; linarith
  have h2 := abs_two_pos (E := E)
  have hint := (integrable_max_one_rpow dx h1).mul_prod (integrable_line dy h2')
  refine (hint.const_mul (M * 𝐍 E 2 ^ (-γ))).mono' (continuous_cell hf g).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  obtain ⟨b, c⟩ := p
  have hρ : 0 < max 1 (𝐍 E (pivot b c)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hb : 0 < max 1 (𝐍 E b) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hc : 0 < max 1 (𝐍 E c.val) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hsplit : max 1 (𝐍 E (pivot b c)) ^ (-(s.re + 1)) =
      max 1 (𝐍 E (pivot b c)) ^ (-γ) * max 1 (𝐍 E (pivot b c)) ^ (-γ) := by
    rw [← Real.rpow_add hρ, hγdef]
    congr 1
    ring
  have hb' : max 1 (𝐍 E (pivot b c)) ^ (-γ) ≤ max 1 (𝐍 E b) ^ (-(2 * γ)) := by
    calc max 1 (𝐍 E (pivot b c)) ^ (-γ) ≤ (max 1 (𝐍 E b) ^ 2) ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (sq_le_rho b c) (by linarith)
      _ = max 1 (𝐍 E b) ^ (-(2 * γ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
          congr 1
          push_cast
          ring
  have hc' : max 1 (𝐍 E (pivot b c)) ^ (-γ) ≤ 𝐍 E 2 ^ (-γ) * max 1 (𝐍 E c.val) ^ (-γ) := by
    rw [← Real.mul_rpow h2.le hc.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos h2 hc) (line_le_rho b c) (by linarith)
  calc ‖Function.uncurry (cell f g) (b, c)‖ ≤ M * max 1 (𝐍 E (pivot b c)) ^ (-(s.re + 1)) :=
        hM b c
    _ ≤ M * (max 1 (𝐍 E b) ^ (-(2 * γ)) * (𝐍 E 2 ^ (-γ) * max 1 (𝐍 E c.val) ^ (-γ))) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hb' hc' (by positivity) (by positivity)) hM0
    _ = M * 𝐍 E 2 ^ (-γ) * (max 1 (𝐍 E (b, c).1) ^ (-(2 * γ)) *
          max 1 (𝐍 E (b, c).2.val) ^ (-γ)) := by ring

end Analysis

section Intertwining

variable {F : Type u} {E : Type v}
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]

local notation "σ" => conjugation F E
local notation "ι" => fieldInvolution F E

omit [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [FiniteDimensional F E] [IsModuleTopology F E] in
private theorem ratio_bar_inv (a : Eˣ) : ratio F (barUnit ι a)⁻¹ = ratio F a := by
  apply Subtype.ext
  change (barUnit ι a)⁻¹ / barUnit ι (barUnit ι a)⁻¹ = a / barUnit ι a
  rw [map_inv, barUnit_barUnit, inv_div_inv]

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero E]
  [FiniteDimensional F E] in
private theorem reflected_apply (χ : Quasicharacter E) (a : Eˣ) :
    (reflected F χ a : ℂ) = (χ (barUnit ι a)⁻¹ : ℂ) := by
  rw [map_inv]
  rfl

/-- The scalar `(a σ(a))⁻¹` of `F`, written with the half trace. -/
private def normInv (a : Eˣ) : F := (Algebra.trace F E ((a : E) * σ (a : E)) / 2)⁻¹

omit [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [FiniteDimensional F E] [IsModuleTopology F E] in
private theorem algebraMap_normInv (a : Eˣ) :
    algebraMap F E (normInv a) * ((a : E) * σ (a : E)) = 1 := by
  have hd : σ (a : E) ≠ 0 := (barUnit ι a).ne_zero
  have h : algebraMap F E (Algebra.trace F E ((a : E) * σ (a : E)) / 2) = (a : E) * σ (a : E) := by
    rw [map_div₀, algebraMap_trace, map_mul, conjugation_involutive F E (a : E), map_ofNat]
    ring
  rw [normInv, map_inv₀, h, inv_mul_cancel₀ (mul_ne_zero a.ne_zero hd)]

omit [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [FiniteDimensional F E] [IsModuleTopology F E] in
private theorem normInv_ne_zero (a : Eˣ) : normInv (F := F) a ≠ 0 := by
  intro h
  have h' := algebraMap_normInv (F := F) a
  rw [h, map_zero, zero_mul] at h'
  exact zero_ne_one h'

omit [CharZero F] in
private theorem abs_normInv (a : Eˣ) : 𝐍 F (normInv (F := F) a) = (𝐍 E a)⁻¹ := by
  have ha : 0 < 𝐍 E a := (AbsoluteValue.pos_iff _).mpr a.ne_zero
  have h1 := congrArg (𝐍 E) (algebraMap_normInv (F := F) a)
  rw [map_mul, map_mul, abs_conjugation, map_one, abs_algebraMap] at h1
  have h2 : (𝐍 F (normInv (F := F) a) * 𝐍 E a) ^ 2 = 1 := by
    rw [mul_pow, ← h1]
    ring
  rw [pow_eq_one_iff_of_nonneg (mul_nonneg (AbsoluteValue.nonneg _ _) ha.le) two_ne_zero] at h2
  exact eq_inv_of_mul_eq_one_left h2

omit [CharZero F] [CharZero E] in
private theorem abs_scale (a : Eˣ) : 𝐍 E (σ (a : E) / (a : E) ^ 2) = (𝐍 E a)⁻¹ := by
  have ha : 0 < 𝐍 E a := (AbsoluteValue.pos_iff _).mpr a.ne_zero
  rw [map_div₀, map_pow, abs_conjugation, pow_two, div_mul_eq_div_div, div_self ha.ne', one_div]

omit [CharZero F] [CharZero E] in
private theorem absPower_reflect (a : Eˣ) (s : ℂ) :
    TateRecovery.absPower (barUnit ι a)⁻¹ (s + 1) * ((𝐍 E a : ℝ) : ℂ) * ((𝐍 E a : ℝ) : ℂ) =
      TateRecovery.absPower a (-s + 1) := by
  have ha : 0 < 𝐍 E a := (AbsoluteValue.pos_iff _).mpr a.ne_zero
  have hbar : 𝐍 E (((barUnit ι a)⁻¹ : Eˣ) : E) = (𝐍 E a)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, barUnit_val, fieldInvolution_bar, abs_conjugation]
  have hexp : ((𝐍 E a : ℝ) : ℂ) = Complex.exp (Real.log (𝐍 E a) : ℝ) := by
    rw [← Complex.ofReal_exp, Real.exp_log ha]
  simp only [TateRecovery.absPower]
  rw [hbar, Real.log_inv, hexp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]
variable {s : ℂ} {χ : Quasicharacter E} {μ : ContinuousMonoidHom (normOne F E) ℂˣ}

omit [CharZero F] [MeasurableSpace F] [BorelSpace F] [BorelSpace E] in
/-- The intertwining integral of a smooth section is locally constant. -/
theorem isLocallyConstant_intertwine (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)) {f : group F E → ℂ} (hf : f ∈ induced s χ μ) :
    IsLocallyConstant (intertwine dx dy f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  rw [← map_mul_left_nhds_one g, Filter.eventually_map]
  filter_upwards [eventually_cell_mul_eq hf g] with k hk
  simp only [intertwine, hk]

/-- The reflected transformation law of the intertwining integral. -/
theorem intertwine_law (dx : AdditiveHaarMeasure E) (dy : AdditiveHaarMeasure (TraceZero F E))
    {f : group F E → ℂ} (hf : f ∈ induced s χ μ) (a : Eˣ) (b0 : E) (c0 : TraceZero F E)
    (g : group F E) :
    intertwine dx dy f (m F E a * n b0 c0 * g) =
      (reflected F χ a : ℂ) * (μ ((ratio F a)⁻¹) : ℂ) * TateRecovery.absPower a (-s + 1) *
        intertwine dx dy f g := by
  obtain ⟨u, hu⟩ : ∃ u : E, u = σ (a : E) / (a : E) ^ 2 := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact div_ne_zero (barUnit ι a).ne_zero (pow_ne_zero 2 a.ne_zero)
  have hr := algebraMap_normInv (F := F) a
  have hr0 := normInv_ne_zero (F := F) a
  set K : ℂ := (χ (barUnit ι a)⁻¹ : ℂ) * (μ ((ratio F (barUnit ι a)⁻¹)⁻¹) : ℂ) *
    TateRecovery.absPower (barUnit ι a)⁻¹ (s + 1) with hK
  have hpt : ∀ x y, cell f (m F E a * n b0 c0 * g) x y =
      K * cell f g (u * x + b0) (lineMap y (normInv a) + c0 + skew F (u * x) b0) := by
    intro x y
    have e1 : (w F E)⁻¹ * n x y * (m F E a * n b0 c0 * g) =
        m F E (barUnit ι a)⁻¹ * n 0 0 *
          ((w F E)⁻¹ * n (u * x + b0) (lineMap y (normInv a) + c0 + skew F (u * x) b0) * g) := by
      calc (w F E)⁻¹ * n x y * (m F E a * n b0 c0 * g)
          = (w F E)⁻¹ * (n x y * m F E a) * n b0 c0 * g := by simp only [mul_assoc]
        _ = ((w F E)⁻¹ * m F E a) * n (u * x) (lineMap y (normInv a)) * n b0 c0 * g := by
            rw [n_mul_m x y a _ hr, ← hu]
            simp only [mul_assoc]
        _ = m F E (barUnit ι a)⁻¹ * (w F E)⁻¹ *
              (n (u * x) (lineMap y (normInv a)) * n b0 c0) * g := by
            rw [w_mul_m]
            simp only [mul_assoc]
        _ = _ := by
            rw [n_mul, n_zero, mul_one]
            simp only [mul_assoc]
    simp only [cell]
    rw [e1, hf.2]
  have hinner : ∀ x, ∫ y, cell f g (u * x + b0)
      (lineMap y (normInv a) + c0 + skew F (u * x) b0) ∂dy.measure =
      (((𝐍 F (normInv (F := F) a))⁻¹ : ℝ) : ℂ) * ∫ z, cell f g (u * x + b0) z ∂dy.measure := by
    intro x
    simp only [add_assoc]
    refine (integral_comp_lineMap dy.measure hr0
      (fun z => cell f g (u * x + b0) (z + (c0 + skew F (u * x) b0)))).trans ?_
    congr 1
    exact integral_add_right_eq_self (fun z => cell f g (u * x + b0) z) _
  have houter : ∫ x, (∫ z, cell f g (u * x + b0) z ∂dy.measure) ∂dx.measure =
      (((𝐍 E u)⁻¹ : ℝ) : ℂ) * intertwine dx dy f g := by
    refine (integral_comp_mul_left dx.measure hu0
      (fun x => ∫ z, cell f g (x + b0) z ∂dy.measure)).trans ?_
    congr 1
    exact integral_add_right_eq_self (fun x => ∫ z, cell f g x z ∂dy.measure) b0
  calc intertwine dx dy f (m F E a * n b0 c0 * g)
      = ∫ x, ∫ y, K * cell f g (u * x + b0)
          (lineMap y (normInv a) + c0 + skew F (u * x) b0) ∂dy.measure ∂dx.measure := by
        simp only [intertwine, hpt]
    _ = K * ((((𝐍 F (normInv (F := F) a))⁻¹ : ℝ) : ℂ) *
          ((((𝐍 E u)⁻¹ : ℝ) : ℂ) * intertwine dx dy f g)) := by
        simp only [integral_const_mul, hinner]
        rw [houter]
    _ = _ := by
        rw [abs_normInv, hu, abs_scale (F := F), inv_inv, reflected_apply, ← absPower_reflect (F := F), hK,
          ratio_bar_inv]
        ring

variable (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (hμ : ∀ a, ‖(μ a : ℂ)‖ = 1)
include hχ hμ

private theorem inner_add (dy : Measure (TraceZero F E)) [dy.IsAddHaarMeasure]
    (hs : -1 / 2 < s.re) {f₁ f₂ : group F E → ℂ} (hf₁ : f₁ ∈ induced s χ μ)
    (hf₂ : f₂ ∈ induced s χ μ) (g : group F E) (b : E) :
    ∫ c, cell (f₁ + f₂) g b c ∂dy = ∫ c, cell f₁ g b c ∂dy + ∫ c, cell f₂ g b c ∂dy :=
  integral_add (integrable_cell_line dy hs hχ hμ hf₁ g b) (integrable_cell_line dy hs hχ hμ hf₂ g b)

private theorem intertwine_add (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)) (hs : 0 < s.re) {f₁ f₂ : group F E → ℂ}
    (hf₁ : f₁ ∈ induced s χ μ) (hf₂ : f₂ ∈ induced s χ μ) (g : group F E) :
    intertwine dx dy (f₁ + f₂) g = intertwine dx dy f₁ g + intertwine dx dy f₂ g := by
  have hs' : -1 / 2 < s.re := by linarith
  obtain ⟨_, _⟩ := line_topology' (F := F) (E := E)
  unfold intertwine
  simp_rw [inner_add hχ hμ dy.measure hs' hf₁ hf₂ g]
  exact integral_add (integrable_cell_prod dx.measure dy.measure hs hχ hμ hf₁ g).integral_prod_left
    (integrable_cell_prod dx.measure dy.measure hs hχ hμ hf₂ g).integral_prod_left

private theorem integrable_whittaker_outer (ψE : UnitaryAdditiveCharacter E)
    (dx : AdditiveHaarMeasure E) (dy : AdditiveHaarMeasure (TraceZero F E)) (hs : 0 < s.re)
    {f : group F E → ℂ} (hf : f ∈ induced s χ μ) :
    Integrable (fun b => (∫ c, cell f 1 b c ∂dy.measure) * ψE.complex (-b)) dx.measure := by
  obtain ⟨_, _⟩ := line_topology' (F := F) (E := E)
  have hI : Integrable (fun b => ∫ c, cell f 1 b c ∂dy.measure) dx.measure :=
    (integrable_cell_prod dx.measure dy.measure hs hχ hμ hf 1).integral_prod_left
  refine hI.norm.mono' (hI.aestronglyMeasurable.mul
    (ψE.continuous_complex.comp continuous_neg).aestronglyMeasurable) (ae_of_all _ fun b => ?_)
  simp only [norm_mul, UnitaryAdditiveCharacter.norm_complex, mul_one, le_refl]

omit hχ hμ [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [IsNonarchimedeanLocalField E] [FiniteDimensional F E] [IsModuleTopology F E]
  [MeasurableSpace F] [BorelSpace F] [BorelSpace E] in
private theorem whittaker_eq (ψE : UnitaryAdditiveCharacter E) (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)) (f : group F E → ℂ) :
    whittaker ψE dx dy f = ∫ b, (∫ c, cell f 1 b c ∂dy.measure) * ψE.complex (-b) ∂dx.measure := by
  simp only [whittaker, integral_mul_const]

private theorem whittaker_add (ψE : UnitaryAdditiveCharacter E) (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)) (hs : 0 < s.re) {f₁ f₂ : group F E → ℂ}
    (hf₁ : f₁ ∈ induced s χ μ) (hf₂ : f₂ ∈ induced s χ μ) :
    whittaker ψE dx dy (f₁ + f₂) = whittaker ψE dx dy f₁ + whittaker ψE dx dy f₂ := by
  have hs' : -1 / 2 < s.re := by linarith
  rw [whittaker_eq, whittaker_eq, whittaker_eq]
  simp_rw [inner_add hχ hμ dy.measure hs' hf₁ hf₂ 1, add_mul]
  exact integral_add (integrable_whittaker_outer hχ hμ ψE dx dy hs hf₁)
    (integrable_whittaker_outer hχ hμ ψE dx dy hs hf₂)

end Intertwining

/-- AGIKMS §2.7, p. 60: absolute convergence of the rank-one integrals in the indicated
half-planes, and for `Re s > 0` the intertwining map into the reflected induced space and the
Whittaker functional. -/
theorem jacquet (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] :
    JacquetStatement F E := by
  intro dx dy χ μ hχ hμ s
  refine ⟨fun hs f hf g b => integrable_cell_line dy.measure hs hχ hμ hf g b,
    fun hs => ⟨fun f hf g => integrable_cell_prod dx.measure dy.measure hs hχ hμ hf g, ?_,
      fun ψE => ?_⟩⟩
  · refine ⟨{ toFun := fun f => ⟨intertwine dx dy f.val, isLocallyConstant_intertwine dx dy f.2,
                fun a b c g => intertwine_law dx dy f.2 a b c g⟩
              map_add' := fun f₁ f₂ => Subtype.ext (funext fun g =>
                intertwine_add hχ hμ dx dy hs f₁.2 f₂.2 g)
              map_smul' := fun z f => Subtype.ext (funext fun g => by
                simp only [intertwine, cell, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
                  integral_const_mul, RingHom.id_apply]) }, fun f => rfl⟩
  · exact ⟨{ toFun := fun f => whittaker ψE dx dy f.val
             map_add' := fun f₁ f₂ => whittaker_add hχ hμ ψE dx dy hs f₁.2 f₂.2
             map_smul' := fun z f => by
               simp only [whittaker, cell, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
                 mul_assoc, integral_const_mul, RingHom.id_apply] }, fun f => rfl⟩

end Langlands.Endoscopy.SU21
