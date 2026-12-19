import Langlands.Endoscopy.SU21.TraceFourier
import Langlands.BaseChange.WeylHaarScaling
import Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight
import Langlands.LocalField.PadicResidueNormalization
import Langlands.LocalFactor.Abelian.ZetaConvergence
import Langlands.HarmonicAnalysis.ScalarFourierClosureProof
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Langlands.Endoscopy.SU21.TraceMeasureProof
import Langlands.Endoscopy.SU21.TraceConvergenceProof

/-!
# Proof of the two-field Fourier identity of AGIKMS, Lemma 2.7.2

`Langlands.Endoscopy.SU21.traceFourier` proves `TraceFourierStatement`. Every Tate integral is
written against the kernel `kern χ s z = χ(z)|z|^(s-1)` (zero at `z = 0`), and the calculation in
the proof of Lemma 2.7.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin (arXiv:2410.13504v3,
§2.7) is carried out in four steps `stepA`–`stepD`. Each exchange of integrals is made for an
absolutely convergent double integral; the two Fourier inversions are applied for a fixed point
`z` of `E`. The paired Markdown page describes the argument.
-/

set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian
open Langlands.GroupScheme.SU3Root Langlands.BaseChange
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.SU21.TraceFourierProof

universe u v

/-! ### Scaling a measure by a constant factor -/

section Scale

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {e : X → X} {c : ℝ≥0}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem integral_comp_of_map_eq (he : MeasurableEmbedding e) (h : μ.map e = c • μ)
    (g : X → G) : ∫ y, g (e y) ∂μ = (c : ℝ) • ∫ y, g y ∂μ := by
  rw [← he.integral_map, h, integral_smul_nnreal_measure, NNReal.smul_def]

theorem integrable_comp_iff_of_map_eq (he : MeasurableEmbedding e) (h : μ.map e = c • μ)
    (hc : c ≠ 0) (g : X → G) : Integrable (fun y => g (e y)) μ ↔ Integrable g μ := by
  change Integrable (g ∘ e) μ ↔ _
  rw [← he.integrable_map_iff, h]
  constructor
  · intro hg
    have := hg.smul_measure_nnreal (c := c⁻¹)
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  · exact fun hg => hg.smul_measure_nnreal

end Scale

/-! ### The multiplicative kernel `χ(z)|z|^(s-1)` -/

section Kernel

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- `χ(z)|z|^(s-1)`, extended by zero at the origin. -/
def kern (χ : Quasicharacter K) (s : ℂ) (z : K) : ℂ := by
  classical
  exact if hz : z = 0 then 0 else
    (χ (Units.mk0 z hz) : ℂ) *
      Complex.exp ((s - 1) * (Real.log (LocalField.residueNormalizedAbsoluteValue K z) : ℂ))

variable (χ : Quasicharacter K) (s : ℂ)

@[simp] theorem kern_zero : kern χ s (0 : K) = 0 := by simp [kern]

theorem kern_of_ne_zero {z : K} (hz : z ≠ 0) : kern χ s z = (χ (Units.mk0 z hz) : ℂ) *
    Complex.exp ((s - 1) * (Real.log (LocalField.residueNormalizedAbsoluteValue K z) : ℂ)) := by
  simp [kern, hz]

theorem absv_pos {z : K} (hz : z ≠ 0) : 0 < LocalField.residueNormalizedAbsoluteValue K z :=
  (LocalField.residueNormalizedAbsoluteValue K).pos hz

theorem kern_mul (a b : K) : kern χ s (a * b) = kern χ s a * kern χ s b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [kern_of_ne_zero χ s (mul_ne_zero ha hb), kern_of_ne_zero χ s ha, kern_of_ne_zero χ s hb]
  have hu : Units.mk0 (a * b) (mul_ne_zero ha hb) = Units.mk0 a ha * Units.mk0 b hb :=
    Units.ext rfl
  rw [hu, map_mul, Units.val_mul, map_mul, Real.log_mul (absv_pos ha).ne' (absv_pos hb).ne',
    Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

open Classical in
theorem norm_kern (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (z : K) :
    ‖kern χ s z‖ = if z = 0 then 0 else
      Real.exp ((s.re - 1) * Real.log (LocalField.residueNormalizedAbsoluteValue K z)) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [kern_of_ne_zero χ s hz, ite_eq_right_of_eq_false _ _ (eq_false hz), norm_mul, hχ, one_mul,
    Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

theorem norm_kern_eq {χ' : Quasicharacter K} {s' : ℂ} (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1)
    (hχ' : ∀ a, ‖(χ' a : ℂ)‖ = 1) (hs : s.re = s'.re) (z : K) :
    ‖kern χ s z‖ = ‖kern χ' s' z‖ := by
  rw [norm_kern χ s hχ, norm_kern χ' s' hχ', hs]

/-- Multiplying by `|z|` raises the exponent by one. -/
theorem kern_mul_abs (z : K) :
    kern χ s z * (LocalField.residueNormalizedAbsoluteValue K z : ℂ) = kern χ (s + 1) z := by
  by_cases hz : z = 0
  · subst hz; simp
  rw [kern_of_ne_zero χ s hz, kern_of_ne_zero χ (s + 1) hz]
  have h : (LocalField.residueNormalizedAbsoluteValue K z : ℂ) =
      Complex.exp (Real.log (LocalField.residueNormalizedAbsoluteValue K z) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (absv_pos hz)]
  rw [h, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem kern_inv (z : K) (hz : z ≠ 0) :
    kern χ⁻¹ (1 - s) z * kern χ (s + 1) z = 1 := by
  rw [kern_of_ne_zero _ _ hz, kern_of_ne_zero _ _ hz]
  have h1 : ((χ⁻¹ (Units.mk0 z hz) : ℂˣ) : ℂ) * (χ (Units.mk0 z hz) : ℂ) = 1 := by
    have : χ⁻¹ (Units.mk0 z hz) = (χ (Units.mk0 z hz))⁻¹ := rfl
    rw [this, Units.inv_mul]
  calc _ = (((χ⁻¹ (Units.mk0 z hz) : ℂˣ) : ℂ) * (χ (Units.mk0 z hz) : ℂ)) *
      Complex.exp ((1 - s - 1) * (Real.log (LocalField.residueNormalizedAbsoluteValue K z) : ℂ) +
        (s + 1 - 1) * (Real.log (LocalField.residueNormalizedAbsoluteValue K z) : ℂ)) := by
        rw [Complex.exp_add]; ring
    _ = _ := by rw [h1, one_mul, ← Complex.exp_zero]; congr 1; ring

end Kernel

/-! ### Measurability of the kernel -/

section KernelMeasurable

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

attribute [local instance] LocalFieldTopology.t2Space

theorem continuousOn_kern (χ : Quasicharacter K) (s : ℂ) : ContinuousOn (kern χ s) {0}ᶜ := by
  classical
  let toUnit : K → Kˣ := fun z => if h : z = 0 then 1 else Units.mk0 z h
  have hval : ContinuousOn toUnit {0}ᶜ := by
    rw [Units.isEmbedding_val₀.isInducing.continuousOn_iff]
    refine continuousOn_id.congr fun z hz => ?_
    have hz' : z ≠ 0 := hz
    simp [toUnit, hz']
  have habs := Plancherel.continuous_residueNormalizedAbsoluteValue K
  have h1 : ContinuousOn (fun z => ((χ (toUnit z) : ℂˣ) : ℂ)) {0}ᶜ :=
    (Units.continuous_val.comp χ.continuous).comp_continuousOn hval
  have h2 : ContinuousOn (fun z => Complex.exp ((s - 1) *
      (Real.log (LocalField.residueNormalizedAbsoluteValue K z) : ℂ))) {0}ᶜ := by
    refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact habs.continuousOn.log (fun z hz => (absv_pos (show z ≠ 0 from hz)).ne')
  refine (h1.mul h2).congr fun z hz => ?_
  have hz' : z ≠ 0 := hz
  simp [kern, toUnit, hz']

variable [MeasurableSpace K] [BorelSpace K]

theorem measurable_kern (χ : Quasicharacter K) (s : ℂ) : Measurable (kern χ s) :=
  measurable_of_continuousOn_compl_singleton 0 (continuousOn_kern χ s)

end KernelMeasurable

/-! ### Additive Haar scaling on a local field -/

section HaarScaling

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

theorem map_mul_left (μ : Measure K) [μ.IsAddHaarMeasure] {a : K} (ha : a ≠ 0) :
    μ.map (fun z => a * z) = (residueAbsoluteNNReal K a)⁻¹ • μ :=
  map_mul_residueAbsolute K μ a ha

theorem measurableEmbedding_mul_left {a : K} (ha : a ≠ 0) :
    MeasurableEmbedding (fun z : K => a * z) :=
  (Homeomorph.mulLeft₀ a ha).measurableEmbedding

omit [MeasurableSpace K] [BorelSpace K] in
theorem coe_residueAbsoluteNNReal (a : K) :
    ((residueAbsoluteNNReal K a : ℝ≥0) : ℝ) = LocalField.residueNormalizedAbsoluteValue K a :=
  rfl

theorem residueAbsoluteNNReal_inv_ne_zero {a : K} (ha : a ≠ 0) :
    (residueAbsoluteNNReal K a)⁻¹ ≠ 0 :=
  inv_ne_zero (by
    intro h
    exact (absv_pos ha).ne' (congrArg (fun r : ℝ≥0 => (r : ℝ)) h))

theorem integral_mul_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure K) [μ.IsAddHaarMeasure] {a : K} (ha : a ≠ 0)
    (g : K → G) : ∫ z, g (a * z) ∂μ =
      (LocalField.residueNormalizedAbsoluteValue K a)⁻¹ • ∫ z, g z ∂μ := by
  rw [integral_comp_of_map_eq (measurableEmbedding_mul_left ha) (map_mul_left μ ha),
    NNReal.coe_inv, coe_residueAbsoluteNNReal]

theorem integrable_mul_left_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure K) [μ.IsAddHaarMeasure] {a : K} (ha : a ≠ 0)
    (g : K → G) : Integrable (fun z => g (a * z)) μ ↔ Integrable g μ :=
  integrable_comp_iff_of_map_eq (measurableEmbedding_mul_left ha) (map_mul_left μ ha)
    (residueAbsoluteNNReal_inv_ne_zero ha) g

theorem measure_zero (μ : Measure K) [μ.IsAddHaarMeasure] : μ {0} = 0 := by
  have := LinearHaarScaling.Internal.nhdsNE_neBot (F := K)
  exact measure_singleton 0

theorem ae_ne_zero (μ : Measure K) [μ.IsAddHaarMeasure] : ∀ᵐ z ∂μ, z ≠ 0 := by
  rw [ae_iff]
  simpa using measure_zero μ

/-- The scalar factor produced by `z ↦ wz` in a zeta integral. -/
theorem kern_scale_factor (χ : Quasicharacter K) (s : ℂ) {w : K} (hw : w ≠ 0) :
    ((LocalField.residueNormalizedAbsoluteValue K w)⁻¹ : ℂ) * kern χ s w⁻¹ =
      kern χ⁻¹ (1 - s) w := by
  have hw' : w⁻¹ ≠ 0 := inv_ne_zero hw
  rw [kern_of_ne_zero χ s hw', kern_of_ne_zero χ⁻¹ (1 - s) hw, map_inv₀,
    Real.log_inv]
  have hu : Units.mk0 w⁻¹ hw' = (Units.mk0 w hw)⁻¹ := Units.ext rfl
  have hχ : χ⁻¹ (Units.mk0 w hw) = (χ (Units.mk0 w hw))⁻¹ := rfl
  rw [hu, map_inv, hχ]
  have h : ((LocalField.residueNormalizedAbsoluteValue K w)⁻¹ : ℂ) =
      Complex.exp (-(Real.log (LocalField.residueNormalizedAbsoluteValue K w) : ℂ)) := by
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (absv_pos hw)]
  rw [h, Complex.ofReal_neg]
  calc _ = ((χ (Units.mk0 w hw))⁻¹ : ℂˣ) * (Complex.exp (-(Real.log
        (LocalField.residueNormalizedAbsoluteValue K w) : ℂ)) * Complex.exp ((s - 1) *
          -(Real.log (LocalField.residueNormalizedAbsoluteValue K w) : ℂ))) := by ring
    _ = _ := by rw [← Complex.exp_add]; congr 2; ring

/-- Scaling `z ↦ wz` in a zeta integral against `χ(z)|z|^(s-1)`. -/
theorem kern_scale_eq (χ : Quasicharacter K) (s : ℂ) {w : K} (hw : w ≠ 0) (H : K → ℂ)
    (z : K) : H (w * z) * kern χ s z =
      (fun u => kern χ s w⁻¹ * (H u * kern χ s u)) (w * z) := by
  simp only
  rw [← mul_assoc, mul_comm (kern χ s w⁻¹), mul_assoc, ← kern_mul, ← mul_assoc,
    inv_mul_cancel₀ hw, one_mul]

theorem integral_kern_scale (μ : Measure K) [μ.IsAddHaarMeasure] (χ : Quasicharacter K)
    (s : ℂ) {w : K} (hw : w ≠ 0) (H : K → ℂ) :
    ∫ z, H (w * z) * kern χ s z ∂μ = kern χ⁻¹ (1 - s) w * ∫ z, H z * kern χ s z ∂μ := by
  simp_rw [kern_scale_eq χ s hw H]
  rw [integral_mul_left μ hw (fun u => kern χ s w⁻¹ * (H u * kern χ s u)), integral_const_mul,
    Complex.real_smul, ← mul_assoc, Complex.ofReal_inv, kern_scale_factor χ s hw]

theorem integral_norm_kern_scale (μ : Measure K) [μ.IsAddHaarMeasure] (χ : Quasicharacter K)
    (s : ℂ) {w : K} (hw : w ≠ 0) (H : K → ℂ) :
    ∫ z, ‖H (w * z) * kern χ s z‖ ∂μ = ‖kern χ⁻¹ (1 - s) w‖ * ∫ z, ‖H z * kern χ s z‖ ∂μ := by
  simp_rw [kern_scale_eq χ s hw H, norm_mul]
  rw [integral_mul_left μ hw (fun u => ‖kern χ s w⁻¹‖ * (‖H u‖ * ‖kern χ s u‖)),
    integral_const_mul, smul_eq_mul, ← mul_assoc, ← kern_scale_factor χ s hw, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (absv_pos hw).le]

theorem integrable_kern_scale_iff (μ : Measure K) [μ.IsAddHaarMeasure] (χ : Quasicharacter K)
    (s : ℂ) {w : K} (hw : w ≠ 0) (H : K → ℂ) :
    Integrable (fun z => H (w * z) * kern χ s z) μ ↔ Integrable (fun z => H z * kern χ s z) μ := by
  simp_rw [kern_scale_eq χ s hw H]
  rw [integrable_mul_left_iff μ hw (fun u => kern χ s w⁻¹ * (H u * kern χ s u))]
  refine integrable_const_mul_iff (IsUnit.mk0 _ ?_) _
  rw [kern_of_ne_zero χ s (inv_ne_zero hw)]
  exact mul_ne_zero (Units.ne_zero _) (Complex.exp_ne_zero _)

end HaarScaling

/-! ### The quadratic extension and its skew line -/

section Quadratic

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.totallyDisconnectedSpace
  LocalFieldTopology.secondCountableTopology

variable {F : Type u} {E : Type v}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [IsModuleTopology F E]

theorem continuous_algebraMap' : Continuous (algebraMap F E) :=
  IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F E)

theorem abs_algebraMap [FiniteDimensional F E] [Algebra.IsQuadraticExtension F E] (x : F) :
    LocalField.residueNormalizedAbsoluteValue E (algebraMap F E x) =
      LocalField.residueNormalizedAbsoluteValue F x ^ 2 := by
  rw [← TwistedLocalDescent.residueNormalizedAbsoluteValue_norm (F := F), Algebra.norm_algebraMap,
    Algebra.IsQuadraticExtension.finrank_eq_two, map_pow]

variable [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

/-- Multiplication of the skew line by a scalar of the base field. -/
def lineScale (a : F) (y : TraceZero F E) : TraceZero F E := lineMap y a

theorem lineScale_val (a : F) (y : TraceZero F E) :
    (lineScale a y).val = algebraMap F E a * y.val := rfl

theorem lineScale_lineMap (a x : F) (δ : TraceZero F E) :
    lineScale a (lineMap δ x) = lineMap δ (a * x) :=
  Subtype.ext (by simp only [lineScale_val, lineMap, map_mul, mul_assoc])

theorem continuous_lineScale (a : F) : Continuous (lineScale (E := E) a) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

theorem continuous_lineMap (δ : TraceZero F E) : Continuous (lineMap δ) :=
  (continuous_algebraMap'.mul continuous_const).subtype_mk _

theorem lineScale_lineScale (a b : F) (y : TraceZero F E) :
    lineScale a (lineScale b y) = lineScale (a * b) y :=
  Subtype.ext (by simp only [lineScale_val, map_mul, mul_assoc])

theorem lineScale_one (y : TraceZero F E) : lineScale 1 y = y :=
  Subtype.ext (by simp only [lineScale_val, map_one, one_mul])

/-- Scalar multiplication on the skew line by a nonzero scalar, as a homeomorphism. -/
def lineScaleHomeomorph (a : F) (ha : a ≠ 0) : TraceZero F E ≃ₜ TraceZero F E where
  toFun := lineScale a
  invFun := lineScale a⁻¹
  left_inv y := by rw [lineScale_lineScale, inv_mul_cancel₀ ha, lineScale_one]
  right_inv y := by rw [lineScale_lineScale, mul_inv_cancel₀ ha, lineScale_one]
  continuous_toFun := continuous_lineScale a
  continuous_invFun := continuous_lineScale a⁻¹

variable (F E) in
/-- The orthogonal sum coordinate with inverse given by half trace and skew part. -/
def traceSumHomeomorph [CharZero E] [FiniteDimensional F E] : (F × TraceZero F E) ≃ₜ E where
  toFun := traceSum
  invFun z := (Algebra.trace F E z / 2, skewPart F z)
  left_inv := by
    rintro ⟨x, y⟩
    refine Prod.ext ((algebraMap F E).injective ?_) (Subtype.ext ?_)
    · simp only [map_div₀, traceSum, algebraMap_trace, map_ofNat, map_add, AlgEquiv.commutes,
        bar_traceZero]
      ring
    · simp only [traceSum, skewPart, map_add, AlgEquiv.commutes, bar_traceZero]
      ring
  right_inv z := by
    simp only [traceSum, skewPart, map_div₀, algebraMap_trace, map_ofNat]
    ring
  continuous_toFun := (continuous_algebraMap'.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    have ht := IsModuleTopology.continuous_of_linearMap (Algebra.trace F E)
    have hc := IsModuleTopology.continuous_of_linearMap (conjugation F E).toLinearEquiv.toLinearMap
    exact (ht.div_const _).prodMk (((continuous_id.sub hc).div_const _).subtype_mk _)

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]

theorem isClosed_traceZero :
    IsClosed ((Parameters.traceZero (fieldInvolution F E) : AddSubgroup E) : Set E) := by
  have hc := IsModuleTopology.continuous_of_linearMap (conjugation F E).toLinearEquiv.toLinearMap
  have h : ((Parameters.traceZero (fieldInvolution F E) : AddSubgroup E) : Set E) =
      {a | a + conjugation F E a = 0} := by
    ext a
    simp [Parameters.mem_traceZero, fieldInvolution_bar]
  rw [h]
  exact isClosed_eq (continuous_id.add hc) continuous_const

theorem locallyCompactSpace_traceZero : LocallyCompactSpace (TraceZero F E) :=
  isClosed_traceZero.isClosedEmbedding_subtypeVal.locallyCompactSpace

theorem secondCountableTopology_traceZero : SecondCountableTopology (TraceZero F E) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

attribute [local instance] locallyCompactSpace_traceZero secondCountableTopology_traceZero

theorem map_lineScale (dx : Measure F) [dx.IsAddHaarMeasure] {dy : Measure (TraceZero F E)}
    {c : ℝ≥0∞} {δ : TraceZero F E} (hdy : dy = c • dx.map (lineMap δ)) {a : F} (ha : a ≠ 0) :
    dy.map (lineScale a) = (residueAbsoluteNNReal F a)⁻¹ • dy := by
  have hm1 : Measurable (lineScale (E := E) a) := (continuous_lineScale a).measurable
  have hm2 : Measurable (lineMap δ) := (continuous_lineMap δ).measurable
  have hm3 : Measurable (fun x : F => a * x) := (continuous_const.mul continuous_id).measurable
  rw [hdy, Measure.map_smul, Measure.map_map hm1 hm2]
  have h : lineScale a ∘ lineMap δ = lineMap δ ∘ (fun x => a * x) :=
    funext fun x => lineScale_lineMap a x δ
  rw [h, ← Measure.map_map hm2 hm3, map_mul_left dx ha, Measure.map_smul, smul_comm]
  all_goals first
    | exact hm2.aemeasurable
    | exact hm1.aemeasurable

theorem integral_lineScale {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (dx : Measure F) [dx.IsAddHaarMeasure] {dy : Measure (TraceZero F E)}
    {c : ℝ≥0∞} {δ : TraceZero F E} (hdy : dy = c • dx.map (lineMap δ)) {a : F} (ha : a ≠ 0)
    (g : TraceZero F E → G) :
    ∫ y, g (lineScale a y) ∂dy = (LocalField.residueNormalizedAbsoluteValue F a)⁻¹ • ∫ y, g y ∂dy := by
  have he : MeasurableEmbedding (lineScale (E := E) a) := (lineScaleHomeomorph a ha).measurableEmbedding
  rw [integral_comp_of_map_eq he (map_lineScale dx hdy ha), NNReal.coe_inv,
    coe_residueAbsoluteNNReal]

theorem integrable_lineScale_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (dx : Measure F) [dx.IsAddHaarMeasure] {dy : Measure (TraceZero F E)}
    {c : ℝ≥0∞} {δ : TraceZero F E} (hdy : dy = c • dx.map (lineMap δ)) {a : F} (ha : a ≠ 0)
    (g : TraceZero F E → G) :
    Integrable (fun y => g (lineScale a y)) dy ↔ Integrable g dy :=
  integrable_comp_iff_of_map_eq (lineScaleHomeomorph a ha).measurableEmbedding
    (map_lineScale dx hdy ha) (residueAbsoluteNNReal_inv_ne_zero ha) g

theorem measurableEmbedding_traceSum [CharZero E] [FiniteDimensional F E] :
    MeasurableEmbedding (traceSum : F × TraceZero F E → E) :=
  (traceSumHomeomorph F E).measurableEmbedding

variable [CharZero E] [FiniteDimensional F E]

theorem integral_traceSum {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {dz : Measure E} {ρ : Measure (F × TraceZero F E)} {c : ℝ≥0∞}
    (hdz : dz = c • ρ.map traceSum) (g : E → G) :
    ∫ z, g z ∂dz = c.toReal • ∫ p, g (traceSum p) ∂ρ := by
  rw [hdz, integral_smul_measure, measurableEmbedding_traceSum.integral_map]

theorem integrable_traceSum_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {dz : Measure E} {ρ : Measure (F × TraceZero F E)} {c : ℝ≥0∞}
    (hdz : dz = c • ρ.map traceSum) (hc : c ≠ 0) (hc' : c ≠ ∞) (g : E → G) :
    Integrable g dz ↔ Integrable (fun p => g (traceSum p)) ρ := by
  rw [hdz, integrable_smul_measure hc hc', measurableEmbedding_traceSum.integrable_map_iff]
  rfl

theorem traceSum_eq_mul {x : F} (hx : x ≠ 0) (y : TraceZero F E) :
    traceSum (x, y) = algebraMap F E x * (1 + (lineScale x⁻¹ y).val) := by
  rw [traceSum, lineScale_val, mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hx,
    map_one, one_mul]

theorem trace_traceSum [CharZero F] (p : F × TraceZero F E) :
    Algebra.trace F E (traceSum p) / 2 = p.1 := by
  rw [traceSum, map_add, Algebra.trace_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two,
    (mem_traceZero_iff F E p.2.val).mp p.2.property, add_zero, nsmul_eq_mul, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ two_ne_zero]

theorem one_add_ne_zero (y : TraceZero F E) : (1 : E) + y.val ≠ 0 :=
  (shiftUnit y).ne_zero

theorem kern_algebraMap (χ : Quasicharacter E) (s : ℂ) (x : F) :
    kern χ s (algebraMap F E x) = kern (restrictChar F χ) (2 * s - 1) x := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : algebraMap F E x ≠ 0 := (map_ne_zero _).mpr hx
  rw [kern_of_ne_zero χ s hx', kern_of_ne_zero _ _ hx, abs_algebraMap, Real.log_pow]
  have hu : Units.mk0 (algebraMap F E x) hx' =
      Units.map (algebraMap F E).toMonoidHom (Units.mk0 x hx) := Units.ext rfl
  rw [hu]
  congr 2
  push_cast
  ring

theorem restrictChar_inv (χ : Quasicharacter E) :
    restrictChar F χ⁻¹ = (restrictChar F χ)⁻¹ := rfl

end Quadratic

/-! ### Step A: the trace decomposition of `E` -/

section Main

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.totallyDisconnectedSpace
  LocalFieldTopology.secondCountableTopology locallyCompactSpace_traceZero
  secondCountableTopology_traceZero


variable {F : Type u} {E : Type v}
  [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [FiniteDimensional F E] [IsModuleTopology F E]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]


/-- For `x ≠ 0`, the integrand on `F × E₀` factors through the scaled skew line. -/
theorem stepA_integrand (χ : Quasicharacter E) (s : ℂ) (φ : F → ℂ) {x : F} (hx : x ≠ 0)
    (y : TraceZero F E) :
    φ x * kern χ s (traceSum (x, y)) =
      φ x * kern χ s (algebraMap F E x) * kern χ s (1 + (lineScale x⁻¹ y).val) := by
  rw [traceSum_eq_mul hx, kern_mul, mul_assoc]

theorem stepA_factor (χ : Quasicharacter E) (s : ℂ) (x : F) :
    kern χ s (algebraMap F E x) * (LocalField.residueNormalizedAbsoluteValue F x : ℂ) =
      kern (restrictChar F χ) (2 * s) x := by
  rw [kern_algebraMap, kern_mul_abs, sub_add_cancel]

theorem stepA (χ : Quasicharacter E) (s : ℂ) {dx : Measure F} [dx.IsAddHaarMeasure]
    {dy : Measure (TraceZero F E)} [dy.IsAddHaarMeasure] {dz : Measure E}
    {c₁ : ℝ≥0∞} {δ : TraceZero F E} (hdy : dy = c₁ • dx.map (lineMap δ))
    {c₂ : ℝ≥0∞} (hc₂ : c₂ ≠ 0) (hc₂' : c₂ ≠ ∞) (hdz : dz = c₂ • (dx.prod dy).map traceSum)
    (φ : F → ℂ) (hφ : Continuous φ)
    (hZ : Integrable (fun x => φ x * kern (restrictChar F χ) (2 * s) x) dx)
    (hA : Integrable (fun y : TraceZero F E => kern χ s (1 + y.val)) dy) :
    Integrable (fun z => φ (Algebra.trace F E z / 2) * kern χ s z) dz ∧
    ∫ z, φ (Algebra.trace F E z / 2) * kern χ s z ∂dz =
      (c₂.toReal : ℂ) * ((∫ x, φ x * kern (restrictChar F χ) (2 * s) x ∂dx) *
        ∫ y, kern χ s (1 + y.val) ∂dy) := by
  have hmeas : Measurable (fun p : F × TraceZero F E => φ p.1 * kern χ s (traceSum p)) :=
    (hφ.measurable.comp measurable_fst).mul
      ((measurable_kern χ s).comp (measurableEmbedding_traceSum (F := F) (E := E)).measurable)
  have hinner : ∀ x ≠ 0, ∫ y, φ x * kern χ s (traceSum (x, y)) ∂dy =
      φ x * kern (restrictChar F χ) (2 * s) x * ∫ y, kern χ s (1 + y.val) ∂dy := by
    intro x hx
    simp_rw [stepA_integrand χ s φ hx]
    have hl := integral_lineScale dx hdy (inv_ne_zero hx)
      (fun y : TraceZero F E => kern χ s (1 + y.val))
    rw [integral_const_mul, hl, map_inv₀, inv_inv, Complex.real_smul, ← stepA_factor]
    ring
  have hinner_norm : ∀ x ≠ 0, ∫ y, ‖φ x * kern χ s (traceSum (x, y))‖ ∂dy =
      ‖φ x * kern (restrictChar F χ) (2 * s) x‖ * ∫ y, ‖kern χ s (1 + y.val)‖ ∂dy := by
    intro x hx
    simp_rw [stepA_integrand χ s φ hx, norm_mul]
    have hl := integral_lineScale dx hdy (inv_ne_zero hx)
      (fun y : TraceZero F E => ‖kern χ s (1 + y.val)‖)
    rw [integral_const_mul, hl, map_inv₀, inv_inv, smul_eq_mul, ← stepA_factor]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (absv_pos hx).le]
    ring
  have hint : Integrable (fun p : F × TraceZero F E => φ p.1 * kern χ s (traceSum p))
      (dx.prod dy) := by
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_ne_zero dx] with x hx
      simp_rw [stepA_integrand χ s φ hx]
      exact ((integrable_lineScale_iff dx hdy (inv_ne_zero hx)
        (fun y : TraceZero F E => kern χ s (1 + y.val))).mpr hA).const_mul _
    · refine (hZ.norm.mul_const (∫ y, ‖kern χ s (1 + y.val)‖ ∂dy)).congr ?_
      filter_upwards [ae_ne_zero dx] with x hx
      exact (hinner_norm x hx).symm
  refine ⟨?_, ?_⟩
  · rw [integrable_traceSum_iff hdz hc₂ hc₂']
    simp_rw [trace_traceSum]
    exact hint
  · rw [integral_traceSum hdz]
    simp_rw [trace_traceSum]
    rw [integral_prod _ hint, Complex.real_smul]
    congr 1
    rw [← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero dx] with x hx
    exact hinner x hx

/-! ### Step C: Fourier inversion inside the double integral -/

theorem stepC (ψ : UnitaryAdditiveCharacter F) (ψE : UnitaryAdditiveCharacter E)
    (hψE : ∀ z, ψE z = ψ (Algebra.trace F E z))
    (dx : AdditiveHaarMeasure F) (dz : AdditiveHaarMeasure E)
    (φ : F → ℂ) (φh : SchwartzBruhat F) (hinvF : ∀ t, fourierIntegral ψ dx φh t = φ (-t))
    (ϕ : E → ℂ) (ϕh : SchwartzBruhat E) (hinvE : ∀ t, fourierIntegral ψE dz ϕh t = ϕ (-t))
    (z : E) :
    ∫ w, φ (Algebra.trace F E (w * z) / 2) * ϕh w ∂dz.measure =
      ∫ x, φh x * ϕ (algebraMap F E x * z / 2) ∂dx.measure := by
  have hφ : ∀ w, φ (Algebra.trace F E (w * z) / 2) =
      ∫ x, ψ.complex (x * -(Algebra.trace F E (w * z) / 2)) * φh x ∂dx.measure := fun w =>
    ((hinvF _).trans (congrArg φ (neg_neg _))).symm
  have hϕ : ∀ x, ϕ (algebraMap F E x * z / 2) =
      ∫ w, ψE.complex (w * -(algebraMap F E x * z / 2)) * ϕh w ∂dz.measure := fun x =>
    ((hinvE _).trans (congrArg ϕ (neg_neg _))).symm
  have hpt : ∀ w x, ψ.complex (x * -(Algebra.trace F E (w * z) / 2)) =
      ψE.complex (w * -(algebraMap F E x * z / 2)) := by
    intro w x
    rw [UnitaryAdditiveCharacter.complex_apply, UnitaryAdditiveCharacter.complex_apply, hψE]
    congr 2
    have h : w * -(algebraMap F E x * z / 2) = (-(x / 2)) • (w * z) := by
      rw [Algebra.smul_def, map_neg, map_div₀, map_ofNat]
      ring
    rw [h, map_smul, smul_eq_mul]
    ring
  have htr : Continuous (Algebra.trace F E) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.trace F E)
  have hint : Integrable (fun p : E × F =>
      ψ.complex (p.2 * -(Algebra.trace F E (p.1 * z) / 2)) * (ϕh p.1 * φh p.2))
      (dz.measure.prod dx.measure) := by
    have h0 : Integrable (fun p : E × F => ϕh p.1 * φh p.2) (dz.measure.prod dx.measure) :=
      (Continuous.integrable_of_hasCompactSupport (SchwartzBruhat.continuous ϕh)
        (SchwartzBruhat.hasCompactSupport ϕh)).mul_prod
        (Continuous.integrable_of_hasCompactSupport (SchwartzBruhat.continuous φh)
          (SchwartzBruhat.hasCompactSupport φh))
    have hc : Continuous (fun p : E × F => ψ.complex (p.2 * -(Algebra.trace F E (p.1 * z) / 2))) :=
      ψ.continuous_complex.comp (continuous_snd.mul
        (((htr.comp (continuous_fst.mul continuous_const)).div_const _).neg))
    exact h0.bdd_mul hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => (ψ.norm_complex _).le)
  calc ∫ w, φ (Algebra.trace F E (w * z) / 2) * ϕh w ∂dz.measure
      = ∫ w, ∫ x, ψ.complex (x * -(Algebra.trace F E (w * z) / 2)) * (ϕh w * φh x)
          ∂dx.measure ∂dz.measure := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        simp only
        rw [hφ, ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only
        ring
    _ = ∫ x, ∫ w, ψ.complex (x * -(Algebra.trace F E (w * z) / 2)) * (ϕh w * φh x)
          ∂dz.measure ∂dx.measure :=
        integral_integral_swap (f := fun w x =>
          ψ.complex (x * -(Algebra.trace F E (w * z) / 2)) * (ϕh w * φh x)) hint
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only
        rw [hϕ, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        simp only
        rw [hpt]
        ring

/-! ### Step D: the second change of variables -/

theorem stepD_factor (χ : Quasicharacter E) (s : ℂ) (x : F) :
    kern χ⁻¹ (1 - s) (algebraMap F E x / 2) =
      kern (restrictChar F χ)⁻¹ (1 - 2 * s) x * kern χ⁻¹ (1 - s) (2⁻¹ : E) := by
  rw [div_eq_mul_inv, kern_mul, kern_algebraMap, restrictChar_inv,
    show 2 * (1 - s) - 1 = 1 - 2 * s by ring]

theorem stepD (χ : Quasicharacter E) (s : ℂ) (dx : Measure F) [dx.IsAddHaarMeasure]
    (dz : Measure E) [dz.IsAddHaarMeasure]
    (ϕ : E → ℂ) (hϕ : Continuous ϕ) (φh : F → ℂ) (hφh : Continuous φh)
    (hZE : Integrable (fun z => ϕ z * kern χ s z) dz)
    (hZF : Integrable (fun x => φh x * kern (restrictChar F χ)⁻¹ (1 - 2 * s) x) dx) :
    ∫ z, (∫ x, φh x * ϕ (algebraMap F E x * z / 2) ∂dx) * kern χ s z ∂dz =
      kern χ⁻¹ (1 - s) (2⁻¹ : E) * (∫ z, ϕ z * kern χ s z ∂dz) *
        ∫ x, φh x * kern (restrictChar F χ)⁻¹ (1 - 2 * s) x ∂dx := by
  have hw : ∀ x : F, x ≠ 0 → algebraMap F E x / 2 ≠ 0 := fun x hx =>
    div_ne_zero ((map_ne_zero _).mpr hx) two_ne_zero
  have hrew : ∀ (x : F) (z : E),
      ϕ (algebraMap F E x * z / 2) = ϕ (algebraMap F E x / 2 * z) := by
    intro x z
    rw [div_mul_eq_mul_div]
  have hmeas : Measurable (fun p : F × E =>
      φh p.1 * (ϕ (algebraMap F E p.1 / 2 * p.2) * kern χ s p.2)) :=
    (hφh.measurable.comp measurable_fst).mul
      ((hϕ.comp (((continuous_algebraMap'.comp continuous_fst).div_const _).mul
        continuous_snd)).measurable.mul ((measurable_kern χ s).comp measurable_snd))
  have hinner : ∀ x ≠ 0, ∫ z, φh x * (ϕ (algebraMap F E x / 2 * z) * kern χ s z) ∂dz =
      φh x * kern (restrictChar F χ)⁻¹ (1 - 2 * s) x *
        (kern χ⁻¹ (1 - s) (2⁻¹ : E) * ∫ z, ϕ z * kern χ s z ∂dz) := by
    intro x hx
    rw [integral_const_mul, integral_kern_scale dz χ s (hw x hx) ϕ, stepD_factor]
    ring
  have hinner_norm : ∀ x ≠ 0, ∫ z, ‖φh x * (ϕ (algebraMap F E x / 2 * z) * kern χ s z)‖ ∂dz =
      ‖φh x * kern (restrictChar F χ)⁻¹ (1 - 2 * s) x‖ *
        (‖kern χ⁻¹ (1 - s) (2⁻¹ : E)‖ * ∫ z, ‖ϕ z * kern χ s z‖ ∂dz) := by
    intro x hx
    have h : ∀ z, ‖φh x * (ϕ (algebraMap F E x / 2 * z) * kern χ s z)‖ =
        ‖φh x‖ * ‖ϕ (algebraMap F E x / 2 * z) * kern χ s z‖ := fun z => norm_mul _ _
    simp_rw [h]
    rw [integral_const_mul, integral_norm_kern_scale dz χ s (hw x hx) ϕ, stepD_factor,
      norm_mul, norm_mul]
    ring
  have hint : Integrable (fun p : F × E =>
      φh p.1 * (ϕ (algebraMap F E p.1 / 2 * p.2) * kern χ s p.2)) (dx.prod dz) := by
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_ne_zero dx] with x hx
      exact ((integrable_kern_scale_iff dz χ s (hw x hx) ϕ).mpr hZE).const_mul _
    · refine (hZF.norm.mul_const
        (‖kern χ⁻¹ (1 - s) (2⁻¹ : E)‖ * ∫ z, ‖ϕ z * kern χ s z‖ ∂dz)).congr ?_
      filter_upwards [ae_ne_zero dx] with x hx
      exact (hinner_norm x hx).symm
  calc ∫ z, (∫ x, φh x * ϕ (algebraMap F E x * z / 2) ∂dx) * kern χ s z ∂dz
      = ∫ z, ∫ x, φh x * (ϕ (algebraMap F E x / 2 * z) * kern χ s z) ∂dx ∂dz := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only
        rw [hrew]
        ring
    _ = ∫ x, ∫ z, φh x * (ϕ (algebraMap F E x / 2 * z) * kern χ s z) ∂dz ∂dx :=
        (integral_integral_swap (f := fun x z =>
          φh x * (ϕ (algebraMap F E x / 2 * z) * kern χ s z)) hint).symm
    _ = ∫ x, φh x * kern (restrictChar F χ)⁻¹ (1 - 2 * s) x *
          (kern χ⁻¹ (1 - s) (2⁻¹ : E) * ∫ z, ϕ z * kern χ s z ∂dz) ∂dx := by
        refine integral_congr_ae ?_
        filter_upwards [ae_ne_zero dx] with x hx
        exact hinner x hx
    _ = _ := by
        rw [integral_mul_const]
        ring

end Main

/-! ### Step B: the change of variables `z ↦ wz` -/

section StepB

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.secondCountableTopology

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

theorem stepB (μ : Measure K) [μ.IsAddHaarMeasure] (χ : Quasicharacter K) (s : ℂ)
    (Φ ϕh : K → ℂ) (hΦ : Continuous Φ) (hϕh : Continuous ϕh)
    (hΦk : Integrable (fun z => Φ z * kern χ s z) μ)
    (hZ : Integrable (fun w => ϕh w * kern χ⁻¹ (1 - s) w) μ) :
    (∫ z, Φ z * kern χ s z ∂μ) * ∫ w, ϕh w * kern χ⁻¹ (1 - s) w ∂μ =
      ∫ z, (∫ w, Φ (w * z) * ϕh w ∂μ) * kern χ s z ∂μ := by
  have hmeas : Measurable (fun p : K × K => ϕh p.1 * (Φ (p.1 * p.2) * kern χ s p.2)) :=
    (hϕh.measurable.comp measurable_fst).mul
      ((hΦ.comp continuous_mul).measurable.mul ((measurable_kern χ s).comp measurable_snd))
  have hinner : ∀ w ≠ 0, ∫ z, ϕh w * (Φ (w * z) * kern χ s z) ∂μ =
      ϕh w * kern χ⁻¹ (1 - s) w * ∫ z, Φ z * kern χ s z ∂μ := by
    intro w hw
    rw [integral_const_mul, integral_kern_scale μ χ s hw Φ, mul_assoc]
  have hinner_norm : ∀ w ≠ 0, ∫ z, ‖ϕh w * (Φ (w * z) * kern χ s z)‖ ∂μ =
      ‖ϕh w * kern χ⁻¹ (1 - s) w‖ * ∫ z, ‖Φ z * kern χ s z‖ ∂μ := by
    intro w hw
    have h : ∀ z, ‖ϕh w * (Φ (w * z) * kern χ s z)‖ = ‖ϕh w‖ * ‖Φ (w * z) * kern χ s z‖ :=
      fun z => norm_mul _ _
    simp_rw [h]
    rw [integral_const_mul, integral_norm_kern_scale μ χ s hw Φ, norm_mul, mul_assoc]
  have hint : Integrable (fun p : K × K => ϕh p.1 * (Φ (p.1 * p.2) * kern χ s p.2))
      (μ.prod μ) := by
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_ne_zero μ] with w hw
      exact ((integrable_kern_scale_iff μ χ s hw Φ).mpr hΦk).const_mul _
    · refine (hZ.norm.mul_const (∫ z, ‖Φ z * kern χ s z‖ ∂μ)).congr ?_
      filter_upwards [ae_ne_zero μ] with w hw
      exact (hinner_norm w hw).symm
  calc (∫ z, Φ z * kern χ s z ∂μ) * ∫ w, ϕh w * kern χ⁻¹ (1 - s) w ∂μ
      = ∫ w, ∫ z, ϕh w * (Φ (w * z) * kern χ s z) ∂μ ∂μ := by
        rw [mul_comm, ← integral_mul_const]
        refine integral_congr_ae ?_
        filter_upwards [ae_ne_zero μ] with w hw
        rw [hinner w hw]
    _ = ∫ z, ∫ w, ϕh w * (Φ (w * z) * kern χ s z) ∂μ ∂μ :=
        integral_integral_swap (f := fun w z => ϕh w * (Φ (w * z) * kern χ s z)) hint
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        simp only
        ring

end StepB

/-! ### Assembly over a pair of local fields -/

section Core

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.totallyDisconnectedSpace
  LocalFieldTopology.secondCountableTopology locallyCompactSpace_traceZero
  secondCountableTopology_traceZero

variable {F : Type u} {E : Type v}
  [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [FiniteDimensional F E] [IsModuleTopology F E]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]

/-- Steps A–D combined: the identity with every integral written against the kernel. -/
theorem core (ψ : UnitaryAdditiveCharacter F) (ψE : UnitaryAdditiveCharacter E)
    (hψE : ∀ z, ψE z = ψ (Algebra.trace F E z))
    (dx : AdditiveHaarMeasure F) (dy : AdditiveHaarMeasure (TraceZero F E))
    (dz : AdditiveHaarMeasure E)
    {c₁ : ℝ≥0∞} {δ : TraceZero F E} (hdy : dy.measure = c₁ • dx.measure.map (lineMap δ))
    {c₂ : ℝ≥0∞} (hc₂ : c₂ ≠ 0) (hc₂' : c₂ ≠ ∞)
    (hdz : dz.measure = c₂ • (dx.measure.prod dy.measure).map traceSum)
    (χ : Quasicharacter E) (s : ℂ)
    (φ φh : SchwartzBruhat F) (hinvF : ∀ t, fourierIntegral ψ dx φh t = φ (-t))
    (ϕ ϕh : SchwartzBruhat E) (hinvE : ∀ t, fourierIntegral ψE dz ϕh t = ϕ (-t))
    (h₁ : Integrable (fun x => φ x * kern (restrictChar F χ) (2 * s) x) dx.measure)
    (h₂ : Integrable (fun y : TraceZero F E => kern χ s (1 + y.val)) dy.measure)
    (h₃ : Integrable (fun w => ϕh w * kern χ⁻¹ (1 - s) w) dz.measure)
    (h₄ : Integrable (fun z => ϕ z * kern χ s z) dz.measure)
    (h₅ : Integrable (fun x => φh x * kern (restrictChar F χ)⁻¹ (1 - 2 * s) x) dx.measure) :
    (c₂.toReal : ℂ) * (∫ x, φ x * kern (restrictChar F χ) (2 * s) x ∂dx.measure) *
        (∫ y, kern χ s (1 + y.val) ∂dy.measure) *
        ∫ w, ϕh w * kern χ⁻¹ (1 - s) w ∂dz.measure =
      kern χ⁻¹ (1 - s) (2⁻¹ : E) * (∫ z, ϕ z * kern χ s z ∂dz.measure) *
        ∫ x, φh x * kern (restrictChar F χ)⁻¹ (1 - 2 * s) x ∂dx.measure := by
  have hΦ : Continuous (fun z : E => φ (Algebra.trace F E z / 2)) :=
    (SchwartzBruhat.continuous φ).comp
      ((IsModuleTopology.continuous_of_linearMap (Algebra.trace F E)).div_const 2)
  obtain ⟨hint, hA⟩ := stepA χ s hdy hc₂ hc₂' hdz (fun x => φ x)
    (SchwartzBruhat.continuous φ) h₁ h₂
  rw [mul_assoc (c₂.toReal : ℂ), ← hA,
    stepB dz.measure χ s _ ϕh hΦ (SchwartzBruhat.continuous ϕh) hint h₃,
    ← stepD χ s dx.measure dz.measure ϕ (SchwartzBruhat.continuous ϕ) φh
      (SchwartzBruhat.continuous φh) h₄ h₅]
  congr 1
  funext z
  congr 1
  exact stepC ψ ψE hψE dx dz φ φh hinvF ϕ ϕh hinvE z

theorem lineIntegrand_eq (χ : Quasicharacter E) (s : ℂ) (y : TraceZero F E) :
    lineIntegrand χ s y = kern χ s (1 + y.val) := by
  rw [kern_of_ne_zero χ s (one_add_ne_zero y), lineIntegrand, TateRecovery.absPower]
  rfl

end Core

section Constants

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem absPower_half (x : Kˣ) :
    TateRecovery.absPower x (1 / 2) =
      ((ENNReal.ofReal (Real.sqrt (LocalField.residueNormalizedAbsoluteValue K x))).toReal :
        ℂ) := by
  have hx := absv_pos (Units.ne_zero x)
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx,
    TateRecovery.absPower, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem kern_inv_two [CharZero K] (χ : Quasicharacter K) (s : ℂ) :
    kern χ⁻¹ (1 - s) (2⁻¹ : K) =
      (χ (Units.mk0 (2 : K) two_ne_zero) : ℂ) *
        TateRecovery.absPower (Units.mk0 (2 : K) two_ne_zero) s := by
  have h2 : (2⁻¹ : K) ≠ 0 := inv_ne_zero two_ne_zero
  rw [kern_of_ne_zero _ _ h2, TateRecovery.absPower]
  have hu : Units.mk0 (2⁻¹ : K) h2 = (Units.mk0 (2 : K) two_ne_zero)⁻¹ := Units.ext rfl
  have hχ : ((χ⁻¹ (Units.mk0 (2⁻¹ : K) h2) : ℂˣ) : ℂ) =
      (χ (Units.mk0 (2 : K) two_ne_zero) : ℂ) := by
    have : χ⁻¹ (Units.mk0 (2⁻¹ : K) h2) = (χ (Units.mk0 (2⁻¹ : K) h2))⁻¹ := rfl
    rw [this, hu, map_inv, inv_inv]
  rw [hχ, map_inv₀, Real.log_inv, Units.val_mk0]
  congr 2
  push_cast
  ring

end Constants

section Padic

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.totallyDisconnectedSpace
  LocalFieldTopology.secondCountableTopology locallyCompactSpace_traceZero
  secondCountableTopology_traceZero

variable {p : ℕ} [Fact p.Prime]

/-- The zeta integrand of a supplied p-adic realization is the test function times `kern`. -/
theorem zetaIntegrand_eq {K : PadicField.{u} p} (T : K.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (f : K.Carrier → ℂ) (χ : Quasicharacter K.Carrier) (s : ℂ) (x : K.Carrier),
      zetaIntegrand T f χ s x = f x * kern χ s x := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro f χ s x
  by_cases hx : x = 0
  · simp [zetaIntegrand, hx]
  · have h : LocalField.residueNormalizedAbsoluteValue K.Carrier x = T.normalizedAbs x :=
      T.residueNormalizedAbsoluteValue_eq_normalizedAbs x
    rw [kern_of_ne_zero χ s hx, h]
    simp [zetaIntegrand, characterExtension, hx, mul_assoc]

theorem zeta_eq_integral_kern {K : PadicField.{u} p} (T : K.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := borel K.Carrier
    ∀ (μ : Measure K.Carrier) (f : K.Carrier → ℂ) (χ : Quasicharacter K.Carrier) (s : ℂ),
      zeta T μ f χ s = ∫ x, f x * kern χ s x ∂μ := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel K.Carrier
  intro μ f χ s
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => zetaIntegrand_eq T f χ s x)

theorem convergesAt_uniformizer {K : PadicField.{u} p} (T : K.TopologicalData)
    (χ : @Quasicharacter K.Carrier _ T.topology) (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) {s : ℂ}
    (hs : 0 < s.re) : ConvergesAt T (uniformizerUnit T) χ s := by
  have hq : 0 < Real.log (T.residueCardinality : ℝ) :=
    Real.log_pos (by exact_mod_cast T.residueCardinality_gt_one)
  unfold ConvergesAt
  rw [hχ, one_mul, ← Real.exp_zero]
  refine Real.exp_lt_exp.mpr ?_
  have := mul_pos hs hq
  linarith [neg_mul s.re (Real.log (T.residueCardinality : ℝ))]

theorem integrable_kern {K : PadicField.{u} p} (T : K.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := borel K.Carrier
    ∀ (χ : Quasicharacter K.Carrier), (∀ a, ‖(χ a : ℂ)‖ = 1) →
    ∀ (μ : AdditiveHaarMeasure K.Carrier) (f : SchwartzBruhat K.Carrier) (s : ℂ), 0 < s.re →
      Integrable (fun x => f x * kern χ s x) μ.measure := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel K.Carrier
  intro χ hχ μ f s hs
  have h := zeta_integrable T (uniformizerUnit T) (uniformizerUnit_ord T) χ μ f s
    (convergesAt_uniformizer T χ hχ hs)
  exact h.congr (Filter.Eventually.of_forall fun x => zetaIntegrand_eq T f χ s x)

end Padic

end Langlands.Endoscopy.SU21.TraceFourierProof

namespace Langlands.Endoscopy.SU21

open TraceFourierProof

section Final

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.secondCountableTopology
  locallyCompactSpace_traceZero secondCountableTopology_traceZero

/-- AGIKMS, Lemma 2.7.2: the quadratic Fourier identity before applying Tate's equation. -/
theorem traceFourier {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] :
    TraceFourierStatement F E TF TE := by
  let := TF.topology
  let := TE.topology
  let := TF.valuativeRel
  let := TE.valuativeRel
  let := TF.localField
  let := TE.localField
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let : CharZero E.Carrier := Algebra.charZero_of_charZero (Padic p) E.Carrier
  let : FiniteDimensional F.Carrier E.Carrier :=
    Module.Finite.right (Padic p) F.Carrier E.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace E.Carrier
  let := borel F.Carrier
  let := borel E.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let : BorelSpace E.Carrier := ⟨rfl⟩
  have : Algebra.IsSeparable F.Carrier E.Carrier := inferInstance
  unfold TraceFourierStatement
  intro _ ψ dx dy dz hdx hdy hdz χ hχ s hs0 hs1 φ ϕ
  show TateRecovery.absPower (Units.mk0 (2 : E.Carrier) two_ne_zero) (1 / 2) *
      zeta TF dx.measure φ (restrictChar F.Carrier χ) (2 * s) * lineIntegral dy χ s *
      zeta TE dz.measure (fourierTransform (TF.traceCharacter TE ψ) dz ϕ) χ⁻¹ (1 - s) =
    (χ (Units.mk0 (2 : E.Carrier) two_ne_zero) : ℂ) *
      TateRecovery.absPower (Units.mk0 (2 : E.Carrier) two_ne_zero) s *
      zeta TE dz.measure ϕ χ s *
      zeta TF dx.measure (fourierTransform ψ dx φ) (restrictChar F.Carrier χ)⁻¹ (1 - 2 * s)
  -- The Fourier transforms of the test functions are test functions.
  obtain ⟨-, hclosF⟩ := scalarFourierClosure F.Carrier ψ dx hdx
  obtain ⟨-, hclosE⟩ := scalarFourierClosure E.Carrier (TF.traceCharacter TE ψ) dz hdz
  obtain ⟨φh, hφh⟩ := hclosF φ
  obtain ⟨ϕh, hϕh⟩ := hclosE ϕ
  have hφh' : (fourierTransform ψ dx φ : F.Carrier → ℂ) = φh := funext fun y => (hφh y).symm
  have hϕh' : (fourierTransform (TF.traceCharacter TE ψ) dz ϕ : E.Carrier → ℂ) = ϕh :=
    funext fun y => (hϕh y).symm
  have hinvF : ∀ t, fourierIntegral ψ dx φh t = φ (-t) := fun t => by
    rw [← hφh']
    exact (hdx φ).2 t
  have hinvE : ∀ t, fourierIntegral (TF.traceCharacter TE ψ) dz ϕh t = ϕ (-t) := fun t => by
    rw [← hϕh']
    exact (hdz ϕ).2 t
  -- The measures on the skew line and on `E`.
  obtain ⟨-, hTM⟩ := traceMeasure F.Carrier E.Carrier ψ dx hdx
  obtain ⟨hdyδ, hdzm⟩ := hTM dy hdy
  obtain ⟨r, hr0, hr⟩ := exists_ne_zero_add_conjugation_eq_zero F.Carrier E.Carrier
  let δ : TraceZero F.Carrier E.Carrier :=
    ⟨r, by rw [Parameters.mem_traceZero, fieldInvolution_bar]; exact hr⟩
  have hδ : δ ≠ 0 := fun h => hr0 (congrArg Subtype.val h)
  have hdzeq := hdzm dz hdz
  have h2 : (0 : ℝ) < LocalField.residueNormalizedAbsoluteValue E.Carrier 2 :=
    absv_pos two_ne_zero
  have hc₂ :
      ENNReal.ofReal (Real.sqrt (LocalField.residueNormalizedAbsoluteValue E.Carrier 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr h2)).ne'
  -- Unitarity of the characters involved.
  have hχinv : ∀ a, ‖((χ⁻¹ a : ℂˣ) : ℂ)‖ = 1 := fun a => by
    have : χ⁻¹ a = (χ a)⁻¹ := rfl
    rw [this, Units.val_inv_eq_inv_val, norm_inv, hχ, inv_one]
  have hχ₀ : ∀ a, ‖((restrictChar F.Carrier χ a : ℂˣ) : ℂ)‖ = 1 := fun a =>
    hχ (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom a)
  have hχ₀inv : ∀ a, ‖(((restrictChar F.Carrier χ)⁻¹ a : ℂˣ) : ℂ)‖ = 1 := fun a =>
    hχinv (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom a)
  -- Absolute convergence of the five integrals.
  have hre₁ : (2 * s).re = 2 * s.re := by simp [Complex.mul_re]
  have hre₂ : (1 - s).re = 1 - s.re := by simp
  have hre₃ : (1 - 2 * s).re = 1 - 2 * s.re := by simp [Complex.mul_re]
  have h₁ := integrable_kern TF (restrictChar F.Carrier χ) hχ₀ dx φ (2 * s)
    (by rw [hre₁]; linarith)
  have h₂ : Integrable (fun y : TraceZero F.Carrier E.Carrier => kern χ s (1 + y.val))
      dy.measure :=
    ((traceConvergenceStatement F.Carrier E.Carrier dy χ hχ s hs1).1).congr
      (Filter.Eventually.of_forall fun y => lineIntegrand_eq χ s y)
  have h₃ := integrable_kern TE χ⁻¹ hχinv dz ϕh (1 - s) (by rw [hre₂]; linarith)
  have h₄ := integrable_kern TE χ hχ dz ϕ s hs0
  have h₅ := integrable_kern TF (restrictChar F.Carrier χ)⁻¹ hχ₀inv dx φh (1 - 2 * s)
    (by rw [hre₃]; linarith)
  have key := core ψ (TF.traceCharacter TE ψ) (fun z => rfl) dx dy dz (hdyδ δ hδ) hc₂
    ENNReal.ofReal_ne_top hdzeq χ s φ φh hinvF ϕ ϕh hinvE h₁ h₂ h₃ h₄ h₅
  -- The statement in kernel form.
  have e₁ := zeta_eq_integral_kern TF dx.measure φ (restrictChar F.Carrier χ) (2 * s)
  have e₂ : zeta TE dz.measure (fourierTransform (TF.traceCharacter TE ψ) dz ϕ) χ⁻¹ (1 - s) =
      ∫ w, ϕh w * kern χ⁻¹ (1 - s) w ∂dz.measure := by
    rw [hϕh']
    exact zeta_eq_integral_kern TE dz.measure ϕh χ⁻¹ (1 - s)
  have e₃ := zeta_eq_integral_kern TE dz.measure ϕ χ s
  have e₄ : zeta TF dx.measure (fourierTransform ψ dx φ) (restrictChar F.Carrier χ)⁻¹
      (1 - 2 * s) =
      ∫ x, φh x * kern (restrictChar F.Carrier χ)⁻¹ (1 - 2 * s) x ∂dx.measure := by
    rw [hφh']
    exact zeta_eq_integral_kern TF dx.measure φh (restrictChar F.Carrier χ)⁻¹ (1 - 2 * s)
  have e₅ : lineIntegral dy χ s = ∫ y, kern χ s (1 + y.val) ∂dy.measure :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => lineIntegrand_eq χ s y)
  rw [e₁, e₂, e₃, e₄, e₅, absPower_half, ← kern_inv_two]
  exact key

end Final

end Langlands.Endoscopy.SU21
