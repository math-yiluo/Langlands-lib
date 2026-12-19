import Langlands.Endoscopy.SU21.Jacobian
import Langlands.Endoscopy.SU21.TraceMeasureProof
import Langlands.Endoscopy.TateRecoveryHaar
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-! # The two measure changes in the rank-one unitary intertwining integral

This file proves `Langlands.Endoscopy.SU21.JacobianStatement` as the theorem
`Langlands.Endoscopy.SU21.jacobian`: the maps `scalePair` and `substPair` are measurable, and
they push the weighted measures `|2|_E^{-1/2} |x|_E² d×x dy` and
`|2|_E^{3/2} |x(1+y)|_E^{-2} d×x dy` forward to `dx dy`, with residue-normalized absolute
values and no restriction on the residue characteristic.

The first identity is a skew-product computation: for fixed `x`, the line scaling
`y ↦ x x̄ y / 2` multiplies Haar measure on the trace-zero line by `|2|_E^{1/2} / |x|_E`, and
the three densities cancel. The second reduces to the first, since
`x ↦ -2 / conj(x (1 + y))` preserves multiplicative Haar measure for each fixed `y`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Langlands.HarmonicAnalysis Langlands.GroupScheme.SU3Root
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.SU21

universe u v

section Generic

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A skew product whose fibre maps scale the fibre measure by a measurable factor. -/
private theorem map_skew (μ : Measure X) [SigmaFinite μ] (ν : Measure Y) [SigmaFinite ν]
    {g : X × Y → Y} (hg : Measurable g) {c : X → ℝ≥0∞} (hc : Measurable c)
    (hc' : ∀ x, c x ≠ ∞) (h : ∀ x, ν.map (fun y => g (x, y)) = c x • ν) :
    (μ.prod ν).map (fun p => (p.1, g p)) = (μ.withDensity c).prod ν := by
  have hG : Measurable (fun p : X × Y => (p.1, g p)) := measurable_fst.prodMk hg
  have : SigmaFinite (μ.withDensity c) := SigmaFinite.withDensity_of_ne_top' hc'
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply hG (hs.prod ht), Measure.prod_apply (hG (hs.prod ht)),
    withDensity_apply _ hs]
  have key : ∀ x, ν (Prod.mk x ⁻¹' ((fun p : X × Y => (p.1, g p)) ⁻¹' (s ×ˢ t))) =
      s.indicator (fun x => c x * ν t) x := by
    intro x
    by_cases hx : x ∈ s
    · have hpre : Prod.mk x ⁻¹' ((fun p : X × Y => (p.1, g p)) ⁻¹' (s ×ˢ t)) =
          (fun y => g (x, y)) ⁻¹' t := by
        ext y
        simp [hx]
      rw [Set.indicator_of_mem hx, hpre,
        ← Measure.map_apply (show Measurable (fun y => g (x, y)) from
          hg.comp measurable_prodMk_left) ht, h x, Measure.smul_apply, smul_eq_mul]
    · have hpre : Prod.mk x ⁻¹' ((fun p : X × Y => (p.1, g p)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext y
        simp [hx]
      rw [Set.indicator_of_notMem hx, hpre, measure_empty]
  simp_rw [key]
  rw [lintegral_indicator hs, lintegral_mul_const _ hc]

/-- A map of the first factor, depending on the second, that preserves the first measure. -/
private theorem map_fiberwise_eq (μ : Measure X) [SigmaFinite μ] (ν : Measure Y) [SigmaFinite ν]
    {h : X × Y → X} (hh : Measurable h) (hpres : ∀ y, μ.map (fun x => h (x, y)) = μ) :
    (μ.prod ν).map (fun p => (h p, p.2)) = μ.prod ν := by
  have hG : Measurable (fun p : X × Y => (h p, p.2)) := hh.prodMk measurable_snd
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply hG (hs.prod ht), Measure.prod_apply_symm (hG (hs.prod ht))]
  have key : ∀ y, μ ((fun x => (x, y)) ⁻¹' ((fun p : X × Y => (h p, p.2)) ⁻¹' (s ×ˢ t))) =
      t.indicator (fun _ => μ s) y := by
    intro y
    by_cases hy : y ∈ t
    · have hpre : (fun x => (x, y)) ⁻¹' ((fun p : X × Y => (h p, p.2)) ⁻¹' (s ×ˢ t)) =
          (fun x => h (x, y)) ⁻¹' s := by
        ext x
        simp [hy]
      rw [Set.indicator_of_mem hy, hpre,
        ← Measure.map_apply (show Measurable (fun x => h (x, y)) from
          hh.comp measurable_prodMk_right) hs, hpres y]
    · have hpre : (fun x => (x, y)) ⁻¹' ((fun p : X × Y => (h p, p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext x
        simp [hy]
      rw [Set.indicator_of_notMem hy, hpre, measure_empty]
  simp_rw [key]
  rw [lintegral_indicator ht, setLIntegral_const]

/-- Pushing forward a density composed with the map. -/
private theorem map_withDensity_comp (μ : Measure X) {Φ : X → Y} (hΦ : Measurable Φ)
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (fun x => f (Φ x))).map Φ = (μ.map Φ).withDensity f := by
  ext s hs
  rw [Measure.map_apply hΦ hs, withDensity_apply _ (hΦ hs), withDensity_apply _ hs,
    setLIntegral_map hs hf hΦ]

end Generic

section Algebraic

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [FiniteDimensional F E]

/-- The norm of the separable quadratic extension is `x̄ x`. -/
private theorem algebraMap_norm (x : E) :
    algebraMap F E (Algebra.norm F x) = conjugation F E x * x := by
  classical
  rw [Algebra.norm_eq_prod_automorphisms, quadratic_aut_univ F E]
  simp [Ne.symm (conjugation_ne_one F E), mul_comm]

end Algebraic

section Fields

variable {F : Type u} {E : Type v}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [IsModuleTopology F E] [Algebra.IsQuadraticExtension F E]
  [Algebra.IsSeparable F E] [FiniteDimensional F E]

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.secondCountableTopology

private theorem continuous_conjugation : Continuous (conjugation F E) :=
  IsModuleTopology.continuous_of_linearMap (conjugation F E).toLinearEquiv.toLinearMap

private theorem continuous_barUnit : Continuous (barUnit (fieldInvolution F E)) :=
  Units.continuous_map (f := (fieldInvolution F E).bar.toMonoidHom) continuous_conjugation

/-- Conjugation preserves the residue-normalized absolute value. -/
private theorem abs_conjugation (x : E) :
    LocalField.residueNormalizedAbsoluteValue E (conjugation F E x) =
      LocalField.residueNormalizedAbsoluteValue E x := by
  rw [← BaseChange.TwistedLocalDescent.residueNormalizedAbsoluteValue_norm (F := F),
    ← BaseChange.TwistedLocalDescent.residueNormalizedAbsoluteValue_norm (F := F) x]
  congr 1
  apply (algebraMap F E).injective
  rw [algebraMap_norm, algebraMap_norm, conjugation_involutive F E x, mul_comm]

/-- `|2|_F = |2|_E^{1/2}`. -/
private theorem absF_two :
    LocalField.residueNormalizedAbsoluteValue F 2 =
      Real.sqrt (LocalField.residueNormalizedAbsoluteValue E 2) := by
  have h := BaseChange.TwistedLocalDescent.residueNormalizedAbsoluteValue_norm (F := F)
    (algebraMap F E 2)
  rw [Algebra.norm_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two,
    AbsoluteValue.map_pow, map_ofNat (algebraMap F E) 2] at h
  rw [← h, Real.sqrt_sq ((LocalField.residueNormalizedAbsoluteValue F).nonneg 2)]

/-- The scalar `x x̄ / 2` of the line scaling has absolute value `|x|_E / |2|_E^{1/2}` in `F`. -/
private theorem absF_half_norm (x : E) :
    LocalField.residueNormalizedAbsoluteValue F (Algebra.norm F x / 2) =
      LocalField.residueNormalizedAbsoluteValue E x /
        Real.sqrt (LocalField.residueNormalizedAbsoluteValue E 2) := by
  rw [map_div₀, BaseChange.TwistedLocalDescent.residueNormalizedAbsoluteValue_norm,
    absF_two (E := E)]

variable [CharZero F] [CharZero E]

private theorem traceZero_nonzero : ∃ δ : TraceZero F E, δ ≠ 0 := by
  obtain ⟨d, hd, hd'⟩ := exists_ne_zero_add_conjugation_eq_zero F E
  exact ⟨⟨d, hd'⟩, fun h => hd (congrArg Subtype.val h)⟩

private theorem traceZero_topology :
    LocallyCompactSpace (TraceZero F E) ∧ SecondCountableTopology (TraceZero F E) := by
  obtain ⟨δ, hδ⟩ := traceZero_nonzero (F := F) (E := E)
  let e := lineMapEquiv δ hδ
  exact ⟨e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace,
    e.symm.toHomeomorph.secondCountableTopology⟩

private theorem units_topology :
    LocallyCompactSpace Eˣ ∧ SecondCountableTopology Eˣ :=
  ⟨LocalFieldTopology.units_locallyCompactSpace E,
    Units.isEmbedding_val₀.secondCountableTopology⟩

/-- Conjugation of `Eˣ`, as a topological group automorphism. -/
private def conjUnits : Eˣ ≃ₜ* Eˣ where
  toFun := barUnit (fieldInvolution F E)
  invFun := barUnit (fieldInvolution F E)
  left_inv := barUnit_barUnit (fieldInvolution F E)
  right_inv := barUnit_barUnit (fieldInvolution F E)
  map_mul' := map_mul (barUnit (fieldInvolution F E))
  continuous_toFun := continuous_barUnit
  continuous_invFun := continuous_barUnit

private theorem continuous_shiftUnit : Continuous (shiftUnit (F := F) (E := E)) :=
  Units.isEmbedding_val₀.continuous_iff.mpr (continuous_const.add continuous_subtype_val)

private theorem continuous_substUnit :
    Continuous (fun p : Eˣ × TraceZero F E => substUnit p.1 p.2) := by
  unfold substUnit
  exact continuous_const.div' ((continuous_barUnit (F := F)).comp
    (continuous_fst.mul ((continuous_shiftUnit (F := F)).comp continuous_snd)))

private theorem continuous_scaleLine :
    Continuous (fun p : Eˣ × TraceZero F E => scaleLine p.1 p.2) := by
  unfold scaleLine
  have hv : Continuous (fun p : Eˣ × TraceZero F E => (p.1 : E)) :=
    Units.continuous_val.comp continuous_fst
  exact (((hv.mul ((continuous_conjugation (F := F)).comp hv)).div_const 2).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- `|substUnit x y|_E = |2|_E / |x (1 + y)|_E`. -/
private theorem abs_substUnit (x : Eˣ) (y : TraceZero F E) :
    LocalField.residueNormalizedAbsoluteValue E (substUnit x y : E) =
      LocalField.residueNormalizedAbsoluteValue E 2 /
        LocalField.residueNormalizedAbsoluteValue E (x * shiftUnit y : Eˣ) := by
  rw [substUnit, Units.val_div_eq_div_val, map_div₀, Units.val_neg, AbsoluteValue.map_neg,
    Units.val_mk0, barUnit_val, fieldInvolution_bar, abs_conjugation]

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]

private theorem measurable_scaleLine (x : Eˣ) : Measurable (scaleLine (F := F) x) := by
  unfold scaleLine
  exact ((continuous_const.mul continuous_subtype_val).subtype_mk _).measurable

/-- The line scaling `y ↦ x x̄ y / 2` multiplies Haar measure on `E₀` by `|2|_E^{1/2}/|x|_E`. -/
private theorem map_scaleLine (dy : AdditiveHaarMeasure (TraceZero F E)) (x : Eˣ) :
    dy.measure.map (scaleLine x) =
      ENNReal.ofReal (Real.sqrt (LocalField.residueNormalizedAbsoluteValue E 2) /
        LocalField.residueNormalizedAbsoluteValue E x) • dy.measure := by
  obtain ⟨δ, hδ⟩ := traceZero_nonzero (F := F) (E := E)
  let e := lineMapEquiv δ hδ
  have he : Measurable e := e.continuous.measurable
  have he' : Measurable e.symm := e.symm.continuous.measurable
  have ha : Algebra.norm F (x : E) / 2 ≠ 0 :=
    div_ne_zero (Algebra.norm_ne_zero_iff.mpr x.ne_zero) two_ne_zero
  have hcomm : (scaleLine x) ∘ e = e ∘ (fun t => Algebra.norm F (x : E) / 2 * t) := by
    funext t
    apply Subtype.ext
    change (x : E) * conjugation F E (x : E) / 2 * (algebraMap F E t * δ.val) =
      algebraMap F E (Algebra.norm F (x : E) / 2 * t) * δ.val
    rw [map_mul, map_div₀, algebraMap_norm, map_ofNat]
    ring
  let μF : Measure F := dy.measure.map e.symm
  have : μF.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map dy.measure
  have hdy : μF.map e = dy.measure := by
    rw [Measure.map_map he he']
    have hid : (e ∘ e.symm) = id := funext e.apply_symm_apply
    rw [hid, Measure.map_id]
  have hscal : (((BaseChange.residueAbsoluteNNReal F (Algebra.norm F (x : E) / 2))⁻¹ : ℝ≥0) :
      ℝ≥0∞) = ENNReal.ofReal (Real.sqrt (LocalField.residueNormalizedAbsoluteValue E 2) /
        LocalField.residueNormalizedAbsoluteValue E x) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv]
    congr 1
    change (LocalField.residueNormalizedAbsoluteValue F (Algebra.norm F (x : E) / 2))⁻¹ = _
    rw [absF_half_norm, inv_div]
  rw [← hdy, Measure.map_map (measurable_scaleLine x) he, hcomm,
    ← Measure.map_map he (measurable_const_mul _),
    BaseChange.map_mul_residueAbsolute F μF _ ha,
    Measure.map_smul _ he.aemeasurable, hdy, ← hscal, Measure.coe_nnreal_smul]

/-- Additive Haar measure on `E` gives no mass to `0`. -/
private theorem addHaar_singleton_zero (μ : Measure E) [μ.IsAddHaarMeasure] : μ {0} = 0 := by
  have hπ := LocalField.uniformizer_ne_zero E
  have h := congrArg (fun m : Measure E => m {0})
    (BaseChange.map_mul_residueAbsolute E μ _ hπ)
  beta_reduce at h
  rw [Measure.map_apply (measurable_const_mul _) (measurableSet_singleton 0),
    Measure.coe_nnreal_smul_apply] at h
  have hpre : (fun y => LocalField.uniformizer E * y) ⁻¹' {0} = {0} := by
    ext y
    simp [hπ]
  rw [hpre] at h
  have hfin : μ {0} ≠ ∞ := isCompact_singleton.measure_lt_top.ne
  by_contra h0
  have h1 : (1 : ℝ≥0∞) =
      (((BaseChange.residueAbsoluteNNReal E (LocalField.uniformizer E))⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.mul_left_inj h0 hfin).mp (by rw [one_mul]; exact h)
  have h2 : BaseChange.residueAbsoluteNNReal E (LocalField.uniformizer E) = 1 := by
    rw [eq_comm, ENNReal.coe_eq_one, inv_eq_one] at h1
    exact h1.symm ▸ rfl
  have h3 : LocalField.residueNormalizedAbsoluteValue E (LocalField.uniformizer E) = 1 :=
    congrArg (fun z : ℝ≥0 => (z : ℝ)) h2
  rw [LocalField.residueNormalizedAbsoluteValue_uniformizer, zpow_neg_one, inv_eq_one] at h3
  have hq := LocalField.residueCardinality_gt_one E
  have : (LocalField.residueCardinality E : ℝ) = 1 := h3
  exact absurd (by exact_mod_cast this) hq.ne'

section Units

variable [MeasurableSpace Eˣ] [BorelSpace Eˣ]

private theorem measurable_absE :
    Measurable (fun x : Eˣ => LocalField.residueNormalizedAbsoluteValue E (x : E)) :=
  ((Plancherel.continuous_residueNormalizedAbsoluteValue E).comp Units.continuous_val).measurable

private theorem measurable_scalePair : Measurable (scalePair (F := F) (E := E)) := by
  obtain ⟨_, _⟩ := units_topology (E := E)
  obtain ⟨_, _⟩ := traceZero_topology (F := F) (E := E)
  show Measurable (fun p : Eˣ × TraceZero F E => ((p.1 : E), scaleLine p.1 p.2))
  exact (Units.continuous_val.measurable.comp measurable_fst).prodMk
    continuous_scaleLine.measurable

private theorem measurable_substPair : Measurable (substPair (F := F) (E := E)) := by
  obtain ⟨_, _⟩ := units_topology (E := E)
  obtain ⟨_, _⟩ := traceZero_topology (F := F) (E := E)
  show Measurable (scalePair ∘ fun p : Eˣ × TraceZero F E => (substUnit p.1 p.2, p.2))
  exact measurable_scalePair.comp (continuous_substUnit.measurable.prodMk measurable_snd)

/-- Conjugation preserves Haar measure on `Eˣ`: its modulus `c` satisfies `c² = 1`. -/
private theorem map_barUnit (μ : Measure Eˣ) [μ.IsHaarMeasure] [μ.Regular] :
    μ.map (barUnit (fieldInvolution F E)) = μ := by
  have := LocalFieldTopology.units_locallyCompactSpace E
  have hc : mulEquivHaarChar (conjUnits (F := F) (E := E)) = 1 := by
    have h1 : (conjUnits (F := F) (E := E)).trans (conjUnits (F := F) (E := E)) =
        ContinuousMulEquiv.refl Eˣ := by
      ext x
      exact congrArg Units.val (barUnit_barUnit (fieldInvolution F E) x)
    have h2 := congrArg mulEquivHaarChar h1
    rw [mulEquivHaarChar_trans, mulEquivHaarChar_refl] at h2
    exact (sq_eq_sq₀ zero_le zero_le_one).mp (by rw [sq, one_pow]; exact h2)
  have h := mulEquivHaarChar_smul_map μ (conjUnits (F := F) (E := E))
  rw [hc, one_smul] at h
  exact h

/-- The substitution `x ↦ -2 / conj(x (1 + y))` preserves Haar measure on `Eˣ`. -/
private theorem map_substUnit (μ : Measure Eˣ) [μ.IsHaarMeasure] [μ.Regular]
    (y : TraceZero F E) : μ.map (fun x => substUnit x y) = μ := by
  have := LocalFieldTopology.units_locallyCompactSpace E
  have hfun : (fun x => substUnit x y) =
      (fun z => -(Units.mk0 (2 : E) two_ne_zero) * z) ∘ Inv.inv ∘
        (fun z => barUnit (fieldInvolution F E) (shiftUnit y) * z) ∘
          barUnit (fieldInvolution F E) := by
    funext x
    simp only [Function.comp_apply, substUnit, map_mul, div_eq_mul_inv]
    rw [mul_comm (barUnit (fieldInvolution F E) x)]
  have hb : Measurable (barUnit (fieldInvolution F E)) :=
    (continuous_barUnit (F := F) (E := E)).measurable
  have hA : Measurable (fun z : Eˣ => -(Units.mk0 (2 : E) two_ne_zero) * z) :=
    measurable_const_mul _
  have hB : Measurable (fun z : Eˣ => barUnit (fieldInvolution F E) (shiftUnit y) * z) :=
    measurable_const_mul _
  rw [hfun, ← Measure.map_map hA (measurable_inv.comp (hB.comp hb)),
    ← Measure.map_map measurable_inv (hB.comp hb), ← Measure.map_map hB hb,
    map_barUnit μ, map_mul_left_eq_self μ, Measure.map_inv_eq_self μ, map_mul_left_eq_self μ]

/-- The first change of variables. -/
private theorem scale_identity (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)) :
    (((TateRecovery.multiplicativeMeasure dx).prod dy.measure).withDensity
      (fun p => ENNReal.ofReal ((Real.sqrt (LocalField.residueNormalizedAbsoluteValue E 2))⁻¹ *
        LocalField.residueNormalizedAbsoluteValue E (p.1 : E) ^ 2))).map scalePair =
      dx.measure.prod dy.measure := by
  obtain ⟨_, _⟩ := units_topology (E := E)
  obtain ⟨_, _⟩ := traceZero_topology (F := F) (E := E)
  have hH : (TateRecovery.multiplicativeMeasure dx).IsHaarMeasure :=
    TateRecovery.multiplicativeHaar E dx
  let μ := TateRecovery.multiplicativeMeasure dx
  let q := LocalField.residueNormalizedAbsoluteValue E
  let r := Real.sqrt (q 2)
  have hq : ∀ x : Eˣ, 0 < q x := fun x => q.pos x.ne_zero
  have hr : 0 < r := Real.sqrt_pos.mpr (q.pos two_ne_zero)
  let f₀ : Eˣ → ℝ≥0∞ := fun x => ENNReal.ofReal (q x)⁻¹
  let f₁ : Eˣ → ℝ≥0∞ := fun x => ENNReal.ofReal (r⁻¹ * q x ^ 2)
  let c : Eˣ → ℝ≥0∞ := fun x => ENNReal.ofReal (r / q x)
  have hm : Measurable (fun x : Eˣ => q x) := measurable_absE
  have hf₀ : Measurable f₀ := hm.inv.ennreal_ofReal
  have hf₁ : Measurable f₁ := (measurable_const.mul (hm.pow_const 2)).ennreal_ofReal
  have hc : Measurable c := (measurable_const.div hm).ennreal_ofReal
  have hsf : SigmaFinite (μ.withDensity f₁) :=
    SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  have hG : Measurable (fun p : Eˣ × TraceZero F E => (p.1, scaleLine p.1 p.2)) :=
    measurable_fst.prodMk continuous_scaleLine.measurable
  have hP : Measurable (Prod.map (Units.val : Eˣ → E) (id : TraceZero F E → TraceZero F E)) :=
    Units.continuous_val.measurable.prodMap measurable_id
  have hsplit : (scalePair : Eˣ × TraceZero F E → E × TraceZero F E) =
      Prod.map Units.val id ∘ (fun p => (p.1, scaleLine p.1 p.2)) := rfl
  have hdens : f₀ * (f₁ * c) = 1 := by
    funext x
    have h1 := (hq x).ne'
    have h2 := hr.ne'
    simp only [Pi.mul_apply, Pi.one_apply, f₀, f₁, c]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    rw [show (q x)⁻¹ * (r⁻¹ * q x ^ 2 * (r / q x)) = 1 by field_simp, ENNReal.ofReal_one]
  have hμ : (μ.withDensity f₁).withDensity c = dx.measure.comap Units.val := by
    show (((dx.measure.comap Units.val).withDensity f₀).withDensity f₁).withDensity c = _
    rw [← withDensity_mul _ hf₀ hf₁, ← withDensity_mul _ (hf₀.mul hf₁) hc, mul_assoc, hdens,
      withDensity_one]
  have he : MeasurableEmbedding (Units.val : Eˣ → E) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.measurableEmbedding
  have hrange : dx.measure.restrict (Set.range (Units.val : Eˣ → E)) = dx.measure := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (addHaar_singleton_zero dx.measure)]
      with x hx
    exact ⟨Units.mk0 x hx, rfl⟩
  rw [hsplit, ← Measure.map_map hP hG, ← prod_withDensity_left hf₁,
    map_skew (μ.withDensity f₁) dy.measure continuous_scaleLine.measurable hc
      (fun _ => ENNReal.ofReal_ne_top) (fun x => map_scaleLine dy x),
    hμ, ← Measure.map_prod_map _ _ Units.continuous_val.measurable measurable_id,
    Measure.map_id, he.map_comap, hrange]

/-- The second change of variables, reduced to the first. -/
private theorem subst_identity (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)) :
    (((TateRecovery.multiplicativeMeasure dx).prod dy.measure).withDensity
      (fun p => ENNReal.ofReal (Real.sqrt (LocalField.residueNormalizedAbsoluteValue E 2) ^ 3 *
        (LocalField.residueNormalizedAbsoluteValue E (p.1 * shiftUnit p.2 : Eˣ) ^ 2)⁻¹))).map
      substPair = dx.measure.prod dy.measure := by
  obtain ⟨_, _⟩ := units_topology (E := E)
  obtain ⟨_, _⟩ := traceZero_topology (F := F) (E := E)
  have hH : (TateRecovery.multiplicativeMeasure dx).IsHaarMeasure :=
    TateRecovery.multiplicativeHaar E dx
  let Φ : Eˣ × TraceZero F E → Eˣ × TraceZero F E := fun p => (substUnit p.1 p.2, p.2)
  have hΦ : Measurable Φ := continuous_substUnit.measurable.prodMk measurable_snd
  let D : Eˣ × TraceZero F E → ℝ≥0∞ := fun p => ENNReal.ofReal
    ((Real.sqrt (LocalField.residueNormalizedAbsoluteValue E 2))⁻¹ *
      LocalField.residueNormalizedAbsoluteValue E (p.1 : E) ^ 2)
  have hD : Measurable D :=
    (measurable_const.mul ((measurable_absE.comp measurable_fst).pow_const 2)).ennreal_ofReal
  have hdens : (fun p : Eˣ × TraceZero F E => ENNReal.ofReal
      (Real.sqrt (LocalField.residueNormalizedAbsoluteValue E 2) ^ 3 *
        (LocalField.residueNormalizedAbsoluteValue E (p.1 * shiftUnit p.2 : Eˣ) ^ 2)⁻¹)) =
      fun p => D (Φ p) := by
    funext p
    simp only [D, Φ]
    congr 1
    rw [abs_substUnit]
    have h2 := (LocalField.residueNormalizedAbsoluteValue E).nonneg 2
    have h0 : LocalField.residueNormalizedAbsoluteValue E (p.1 * shiftUnit p.2 : Eˣ) ≠ 0 :=
      ((LocalField.residueNormalizedAbsoluteValue E).pos (p.1 * shiftUnit p.2).ne_zero).ne'
    have hr0 : Real.sqrt (LocalField.residueNormalizedAbsoluteValue E 2) ≠ 0 :=
      (Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue E).pos two_ne_zero)).ne'
    set r := Real.sqrt (LocalField.residueNormalizedAbsoluteValue E 2) with hr_def
    have hr2 : LocalField.residueNormalizedAbsoluteValue E 2 = r ^ 2 := (Real.sq_sqrt h2).symm
    rw [hr2]
    field_simp
  have hsplit : (substPair : Eˣ × TraceZero F E → E × TraceZero F E) = scalePair ∘ Φ := rfl
  have hpres : ((TateRecovery.multiplicativeMeasure dx).prod dy.measure).map Φ =
      (TateRecovery.multiplicativeMeasure dx).prod dy.measure :=
    map_fiberwise_eq _ _ continuous_substUnit.measurable (fun y => map_substUnit _ y)
  rw [hdens, hsplit, ← Measure.map_map measurable_scalePair hΦ, map_withDensity_comp _ hΦ hD,
    hpres]
  exact scale_identity dx dy

end Units

end Fields

/-- Both changes of variables of AGIKMS p. 61 in the rank-one unitary intertwining integral. -/
theorem jacobian (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] :
    JacobianStatement F E := by
  intro dx dy q ν r
  let : MeasurableSpace Eˣ := borel Eˣ
  have : BorelSpace Eˣ := ⟨rfl⟩
  exact ⟨measurable_scalePair, measurable_substPair, scale_identity dx dy, subst_identity dx dy⟩

end Langlands.Endoscopy.SU21
