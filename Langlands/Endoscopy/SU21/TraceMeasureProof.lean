import Langlands.Endoscopy.SU21.TraceMeasure
import Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight
import Langlands.Representation.RankinSelberg.PairFactorCharacterChangeMeasures
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct
import Langlands.HarmonicAnalysis.RowTensorDecompositionProof

/-! # Fourier normalization in the quadratic trace decomposition -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.GroupScheme.SU3Root
open Langlands.BaseChange
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.SU21

universe u v

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.totallyDisconnectedSpace
  LocalFieldTopology.secondCountableTopology

private theorem test_one (X : Type*) [Zero X] [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [TotallyDisconnectedSpace X] :
    ∃ f : SchwartzBruhat X, f 0 = 1 := by
  obtain ⟨U, hc, ho, h0, -⟩ := exists_compact_clopen
    (Filter.univ_mem : Set.univ ∈ nhds (0 : X))
  exact ⟨⟨U.indicator (fun _ => 1),
    ((LocallyConstant.const X (1 : ℂ)).indicator ho).isLocallyConstant,
    HasCompactSupport.intro hc (fun _ hx => Set.indicator_of_notMem hx _)⟩,
    Set.indicator_of_mem h0 (fun _ => (1 : ℂ))⟩

/-- Haar proportionality can be tested with just one double integral. -/
private theorem haar_eq_of_double_integral {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] (g : X → X → ℂ)
    (hμ : (∫ y, ∫ x, g x y ∂μ ∂μ) = 1)
    (hν : (∫ y, ∫ x, g x y ∂ν ∂ν) = 1) : μ = ν := by
  let c := Measure.addHaarScalarFactor μ ν
  have h : μ = c • ν := Measure.isAddLeftInvariant_eq_smul μ ν
  have hc : ((c : ℝ) : ℂ) * (c : ℝ) = 1 := by
    rw [h] at hμ
    simp only [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
      integral_const_mul, hν, mul_one] at hμ
    exact hμ
  have hc' : c = 1 := by
    apply (sq_eq_sq₀ zero_le zero_le_one).mp
    rw [one_pow, sq]
    exact_mod_cast hc
  rw [h, hc', one_smul]

section Transport

variable {F : Type u} {E : Type v} [Field F] [Field E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [TopologicalSpace F] [TopologicalSpace E] [MeasurableSpace E]

private theorem line_integral {ψ : UnitaryAdditiveCharacter F}
    {dy : AdditiveHaarMeasure (TraceZero F E)} (hy : LineSelfDual ψ dy)
    (φ : SchwartzBruhat (TraceZero F E)) :
    (∫ t, lineFourier ψ dy φ t ∂dy.measure) = φ 0 := by
  have h := (hy φ).2.2 0
  unfold lineFourier at *
  simpa only [beta, AddSubgroup.coe_zero, mul_zero, map_zero, zero_div,
    AddChar.map_zero_eq_one, one_mul, neg_zero] using h

variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
  [BorelSpace E]

private theorem line_transport {ψ : UnitaryAdditiveCharacter F} (a : Fˣ)
    (e : F ≃ₜ+ TraceZero F E) (he : ∀ x y, beta (e x) (e y) = (a : F) * (x * y))
    (μ : AdditiveHaarMeasure F) (hμ : IsSelfDual (ψ.scale a) μ)
    (ν : AdditiveHaarMeasure (TraceZero F E)) (hν : ν.measure = μ.measure.map e) :
    LineSelfDual ψ ν := by
  have emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hk (x y : F) : ψ.complex (beta (e x) (e y)) = (ψ.scale a).complex (x * y) := by
    rw [he]; rfl
  have hfour (g : TraceZero F E → ℂ) (y : F) :
      lineFourier ψ ν g (e y) = fourierIntegral (ψ.scale a) μ (fun x => g (e x)) y := by
    unfold lineFourier fourierIntegral
    rw [hν, emb.integral_map]
    simp only [hk]
  intro φ
  let f := φ.compLeftInverse e e.symm e.continuous e.symm.continuous e.symm_apply_apply
  have ht (x : F) : lineFourier ψ ν φ (e x) = fourierTransform (ψ.scale a) μ f x :=
    hfour φ x
  refine ⟨?_, ?_, ?_⟩
  · intro z
    obtain ⟨y, rfl⟩ := e.surjective z
    rw [hν, emb.integrable_map_iff]
    simp only [Function.comp_def, hk]
    exact fourierIntegrand_integrable (ψ.scale a) μ f y
  · intro z
    obtain ⟨y, rfl⟩ := e.surjective z
    rw [hν, emb.integrable_map_iff]
    simp only [Function.comp_def, hk, ht]
    exact (hμ f).1 y
  · intro z
    obtain ⟨y, rfl⟩ := e.surjective z
    rw [hfour, funext ht, ← map_neg]
    exact (hμ f).2 y

end Transport

section Algebraic

variable {F : Type u} {E : Type v} [Field F] [Field E] [CharZero E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

private theorem beta_lineMap (δ : TraceZero F E) (x y : F) :
    beta (lineMap δ x) (lineMap δ y) = beta δ δ * (x * y) := by
  apply (algebraMap F E).injective
  simp only [beta_val, map_mul, lineMap]
  ring

variable [CharZero F]

private theorem halfTrace_mul (p q : F × TraceZero F E) :
    Algebra.trace F E ((2 : E)⁻¹ * (traceSum p * traceSum q)) =
      p.1 * q.1 + beta p.2 q.2 := by
  apply (algebraMap F E).injective
  simp only [algebraMap_trace, traceSum, map_mul, map_inv₀, map_ofNat, map_add,
    AlgEquiv.commutes, bar_traceZero, beta_val]
  ring

end Algebraic

section LocalFields

variable {F : Type u} {E : Type v}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [IsModuleTopology F E]

private theorem cont_scalar : Continuous (algebraMap F E) :=
  IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F E)

variable [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [FiniteDimensional F E] [CharZero E]

private theorem beta_abs (δ : TraceZero F E) :
    residueAbsoluteNNReal F (beta δ δ) = residueAbsoluteNNReal E δ.val := by
  apply (sq_eq_sq₀ zero_le zero_le).mp
  have h := TwistedLocalDescent.residueNormalizedAbsoluteValue_norm
    (F := F) (algebraMap F E (beta δ δ))
  rw [Algebra.norm_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two, beta_val] at h
  rw [← map_pow, ← map_pow, sq δ.val]
  exact NNReal.eq h

variable [CharZero F]

/-- The additive homeomorphism from a nonzero skew coordinate. -/
def lineMapEquiv (δ : TraceZero F E) (hδ : δ ≠ 0) : F ≃ₜ+ TraceZero F E where
  toFun := lineMap δ
  invFun y := beta y δ / beta δ δ
  left_inv x := by
    have hd : δ.val ≠ 0 := fun h => hδ (Subtype.ext h)
    apply (algebraMap F E).injective
    simp only [map_div₀, beta_val, lineMap]
    field_simp
  right_inv y := by
    have hd : δ.val ≠ 0 := fun h => hδ (Subtype.ext h)
    apply Subtype.ext
    simp only [lineMap, map_div₀, beta_val]
    field_simp
  map_add' x y := by
    apply Subtype.ext
    simp only [lineMap, map_add, add_mul, AddSubgroup.coe_add]
  continuous_toFun := (cont_scalar.mul continuous_const).subtype_mk _
  continuous_invFun := by
    have ht := IsModuleTopology.continuous_of_linearMap (Algebra.trace F E)
    exact ((ht.comp (continuous_subtype_val.mul continuous_const)).div_const _).div_const _

variable (F E) in
/-- The orthogonal sum coordinate with inverse given by half trace and skew part. -/
def traceSumEquiv : (F × TraceZero F E) ≃ₜ+ E where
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
  map_add' p q := by
    simp only [traceSum, Prod.fst_add, Prod.snd_add, map_add, AddSubgroup.coe_add]
    ring
  continuous_toFun := (cont_scalar.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    have ht := IsModuleTopology.continuous_of_linearMap (Algebra.trace F E)
    have hc := IsModuleTopology.continuous_of_linearMap (conjugation F E).toLinearEquiv.toLinearMap
    exact (ht.div_const _).prodMk (((continuous_id.sub hc).div_const _).subtype_mk _)

omit [FiniteDimensional F E] in
private theorem line_topology :
    LocallyCompactSpace (TraceZero F E) ∧ SecondCountableTopology (TraceZero F E) := by
  obtain ⟨d, hd, hd'⟩ := exists_ne_zero_add_conjugation_eq_zero F E
  let δ : TraceZero F E := ⟨d, hd'⟩
  let e := lineMapEquiv δ (fun h => hd (congrArg Subtype.val h))
  exact ⟨e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace,
    e.symm.toHomeomorph.secondCountableTopology⟩

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]

private theorem exists_line_for_coord {ψ : UnitaryAdditiveCharacter F}
    {dx : AdditiveHaarMeasure F} (hx : IsSelfDual ψ dx)
    (δ : TraceZero F E) (hδ : δ ≠ 0) :
    ∃ dy : AdditiveHaarMeasure (TraceZero F E), LineSelfDual ψ dy ∧
      dy.measure = ENNReal.ofReal (Real.sqrt (LocalField.residueNormalizedAbsoluteValue E δ.val)) •
        dx.measure.map (lineMap δ) := by
  have hd : δ.val ≠ 0 := fun h => hδ (Subtype.ext h)
  have hb : beta δ δ ≠ 0 := by
    intro h
    have h' := beta_val δ δ
    rw [h, map_zero] at h'
    exact mul_ne_zero hd hd h'.symm
  let a := Units.mk0 (beta δ δ) hb
  let c := NNReal.sqrt (residueAbsoluteNNReal E δ.val)
  have hc : 0 < c := NNReal.sqrt_pos.mpr (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hd))
  let μ := dx.scale c hc
  have hμ : IsSelfDual (ψ.scale a) μ := by
    apply hx.scale_of_map a c hc
    have hsq : c ^ 2 = residueAbsoluteNNReal F (beta δ δ) := by
      rw [beta_abs]; exact NNReal.sq_sqrt _
    rw [hsq]
    exact map_mul_residueAbsolute F _ _ hb
  let e := lineMapEquiv δ hδ
  let ν : AdditiveHaarMeasure (TraceZero F E) :=
    ⟨μ.measure.map e, e.isAddHaarMeasure_map μ.measure, Measure.Regular.map e.toHomeomorph⟩
  refine ⟨ν, line_transport a e (beta_lineMap δ) μ hμ ν rfl, ?_⟩
  change (c • dx.measure).map e = ENNReal.ofReal (Real.sqrt (residueAbsoluteNNReal E δ.val : ℝ)) • _
  rw [Measure.map_smul (f := e) c e.continuous.measurable.aemeasurable, ← Real.coe_sqrt,
    ENNReal.ofReal_coe_nnreal, Measure.coe_nnreal_smul]
  rfl

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional F E] in
/-- The positive Fourier kernel on the trace-zero line fixes its Haar normalization. -/
theorem LineSelfDual.unique {ψ : UnitaryAdditiveCharacter F}
    {dy dy' : AdditiveHaarMeasure (TraceZero F E)}
    (hy : LineSelfDual ψ dy) (hy' : LineSelfDual ψ dy') : dy = dy' := by
  obtain ⟨_, _⟩ := line_topology (F := F) (E := E)
  obtain ⟨φ, hφ⟩ := test_one (TraceZero F E)
  exact AdditiveHaarMeasure.ext (haar_eq_of_double_integral _ _
    (fun x y => ψ.complex (beta x y) * φ x)
    ((line_integral hy φ).trans hφ) ((line_integral hy' φ).trans hφ))

private theorem field_integral {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [LocallyCompactSpace K] [T2Space K] [TotallyDisconnectedSpace K]
    [MeasurableSpace K] [BorelSpace K] {χ : UnitaryAdditiveCharacter K} {μ : AdditiveHaarMeasure K}
    (h : IsSelfDual χ μ) (f : SchwartzBruhat K) :
    (∫ y, fourierIntegral χ μ f y ∂μ.measure) = f 0 := by
  have h0 := (h f).2 0
  unfold fourierIntegral at h0
  simp only [mul_zero, AddChar.map_zero_eq_one, one_mul, neg_zero] at h0
  exact h0

omit [FiniteDimensional F E] in
/-- For the half-trace character, Fourier inversion at zero on one tensor
identifies the Haar measure with the transported product. -/
private theorem product_measure {ψ : UnitaryAdditiveCharacter F}
    {dx : AdditiveHaarMeasure F} (hx : IsSelfDual ψ dx)
    {dy : AdditiveHaarMeasure (TraceZero F E)} (hy : LineSelfDual ψ dy)
    {χ : UnitaryAdditiveCharacter E} {μ : AdditiveHaarMeasure E} (hμ : IsSelfDual χ μ)
    (hk : ∀ p q : F × TraceZero F E, χ.complex (traceSum p * traceSum q) =
      ψ.complex (p.1 * q.1) * ψ.complex (beta p.2 q.2)) :
    μ.measure = (dx.measure.prod dy.measure).map traceSum := by
  obtain ⟨_, _⟩ := line_topology (F := F) (E := E)
  obtain ⟨f, hf⟩ := test_one F
  obtain ⟨g, hg⟩ := test_one (TraceZero F E)
  let e := traceSumEquiv F E
  let φ := (f.tensor g).compLeftInverse e.symm e e.symm.continuous e.continuous e.apply_symm_apply
  have hφ (p : F × TraceZero F E) : φ (e p) = f p.1 * g p.2 := by
    change (f.tensor g) (e.symm (e p)) = _
    rw [e.symm_apply_apply]
    rfl
  have h0 : φ 0 = 1 := by
    rw [← map_zero e, hφ]
    change f 0 * g 0 = 1
    rw [hf, hg, one_mul]
  let m := dx.measure.prod dy.measure
  have : (m.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map m
  refine haar_eq_of_double_integral μ.measure (m.map e) (fun z w => χ.complex (z * w) * φ z)
    ((field_integral hμ φ).trans h0) ?_
  have emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have inner (q : F × TraceZero F E) :
      (∫ z, χ.complex (z * e q) * φ z ∂m.map e) =
        fourierIntegral ψ dx f q.1 * lineFourier ψ dy g q.2 := by
    rw [emb.integral_map]
    refine Eq.trans ?_ (integral_prod_mul
      (fun x => ψ.complex (x * q.1) * f x) (fun y => ψ.complex (beta y q.2) * g y))
    apply integral_congr_ae
    filter_upwards with p
    rw [hφ]
    change χ.complex (traceSum p * traceSum q) * _ = _
    rw [hk]
    ring
  rw [emb.integral_map]
  simp_rw [inner]
  rw [integral_prod_mul, field_integral hx, line_integral hy, hf, hg, one_mul]

private theorem trace_quotient {ψ : UnitaryAdditiveCharacter F}
    {dx : AdditiveHaarMeasure F} (hx : IsSelfDual ψ dx)
    {dy : AdditiveHaarMeasure (TraceZero F E)} (hy : LineSelfDual ψ dy)
    {dz : AdditiveHaarMeasure E} (hz : IsSelfDual (ψ.tracePullback (E := E)) dz) :
    dz.measure = ENNReal.ofReal (Real.sqrt (LocalField.residueNormalizedAbsoluteValue E 2)) •
      (dx.measure.prod dy.measure).map traceSum := by
  have h2 : (2 : E) ≠ 0 := two_ne_zero
  let a := Units.mk0 (2 : E)⁻¹ (inv_ne_zero h2)
  let c := NNReal.sqrt (residueAbsoluteNNReal E 2)
  have hc : 0 < c := NNReal.sqrt_pos.mpr (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr h2))
  have hμ : IsSelfDual ((ψ.tracePullback (E := E)).scale a) (dz.scale c⁻¹ (inv_pos.mpr hc)) := by
    apply hz.scale_of_map
    change dz.measure.map (fun x => (2 : E)⁻¹ * x) = _
    rw [map_mul_residueAbsolute E _ _ (inv_ne_zero h2), map_inv₀, inv_pow, NNReal.sq_sqrt]
  have heq := product_measure hx hy hμ (by
    intro p q
    change ψ.complex (Algebra.trace F E ((2 : E)⁻¹ * (traceSum p * traceSum q))) = _
    rw [halfTrace_mul, AddChar.map_add_eq_mul])
  change dz.measure = ENNReal.ofReal (Real.sqrt (residueAbsoluteNNReal E 2 : ℝ)) • _
  rw [← heq, AdditiveHaarMeasure.scale_measure, ← Real.coe_sqrt,
    ENNReal.ofReal_coe_nnreal, Measure.coe_nnreal_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

end LocalFields

/-- Self-dual Haar measure on the skew line and its quotient factor in the trace decomposition. -/
theorem traceMeasure (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] :
    TraceMeasureStatement F E := by
  unfold TraceMeasureStatement
  intro ψ dx hx
  constructor
  · obtain ⟨d, hd, hd'⟩ := exists_ne_zero_add_conjugation_eq_zero F E
    let δ : TraceZero F E := ⟨d, hd'⟩
    obtain ⟨dy, hy, -⟩ := exists_line_for_coord hx δ (fun h => hd (congrArg Subtype.val h))
    exact ⟨dy, hy⟩
  · intro dy hy
    refine ⟨?_, fun dz hz => trace_quotient hx hy hz⟩
    intro δ hδ
    obtain ⟨ν, hν, h⟩ := exists_line_for_coord hx δ hδ
    rw [hy.unique hν]
    exact h

end Langlands.Endoscopy.SU21
