import Langlands.HarmonicAnalysis.HaarLine.Basic
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.Local.QuotientMeasureExistence

/-!
# Quotient measures on `H \ G` and the line `Mes G ⊗ Mes(H)^*`

A quotient measure `ν` on the left coset space `H \ G` is compatible with `(μG, μH)` when the
Weil formula `∫_{H\G} ∫_H f(h g) dμH(h) dν = ∫_G f dμG` holds
(`Langlands.QuotientIntegration.IsCompatible`). Changing the Haar measures by
`μG' = a • μG` and `μH' = b • μH` changes the compatible measure to `(a / b) • ν`. So the
compatible quotient measures form the line `Mes G ⊗ Mes(H)^*`, and integration over `H \ G`
is a functional on this line that needs no choice of Haar measures.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure TensorProduct
open scoped NNReal

universe u

namespace Langlands.QuotientIntegration

/-! ## Rescaling compatible triples -/

section Rescaling

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  {H : Subgroup G} [MeasurableSpace H] [MeasurableMul H] [MeasurableSpace (LeftQuotient H)]

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [MeasurableSpace (LeftQuotient H)] in
/-- The fiber average for `b • μH` is `b` times the fiber average for `μH`. -/
theorem quotientAverage_smul_apply (μH : Measure H) [IsMulRightInvariant μH] (b : ℝ≥0)
    (f : G → ℂ) (q : LeftQuotient H) :
    quotientAverage H (b • μH) f q = (b : ℂ) * quotientAverage H μH f q := by
  induction q using Quotient.inductionOn with
  | h g =>
    rw [quotientAverage_mk, quotientAverage_mk, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul]

/-- **Rescaling a compatible triple.** If `ν` is compatible with `(μG, μH)` then `(a / b) • ν`
is compatible with `(a • μG, b • μH)`, for nonzero `a b : ℝ≥0`. -/
theorem IsCompatible.smul_smul {μG : Measure G} {μH : Measure H} [IsMulRightInvariant μH]
    {ν : Measure (LeftQuotient H)} (h : IsCompatible H μG μH ν) {a b : ℝ≥0} (ha : a ≠ 0)
    (hb : b ≠ 0) : IsCompatible H (a • μG) (b • μH) ((a / b) • ν) where
  nonzero := by
    rw [Ne, smul_eq_zero, not_or]
    exact ⟨by exact_mod_cast div_ne_zero ha hb, h.nonzero⟩
  regular := by
    have := h.regular
    infer_instance
  right_invariant g := (h.right_invariant g).smul_measure (a / b)
  averaging_integrable f hf hfc := by
    have hfun : quotientAverage H (b • μH) f = fun q => (b : ℂ) * quotientAverage H μH f q :=
      funext (quotientAverage_smul_apply μH b f)
    rw [hfun]
    exact ((h.averaging_integrable f hf hfc).smul_measure_nnreal (c := a / b)).const_mul _
  integral_formula f hf hfc := by
    have hb' : ((b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb
    simp_rw [quotientAverage_smul_apply]
    rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_const_mul,
      h.integral_formula f hf hfc, NNReal.smul_def, NNReal.smul_def, Complex.real_smul,
      Complex.real_smul, NNReal.coe_div, Complex.ofReal_div]
    field_simp

/-- Compatibility depends only on the measures, not on the instance arguments. -/
theorem IsCompatible.congr_measures {μG μG' : Measure G} {μH μH' : Measure H}
    [IsMulRightInvariant μH] [IsMulRightInvariant μH'] {ν : Measure (LeftQuotient H)}
    (h : IsCompatible H μG μH ν) (hG : μG = μG') (hH : μH = μH') : IsCompatible H μG' μH' ν := by
  subst hG hH
  exact h

end Rescaling

/-! ## Change of Haar measures for compatible quotient measures -/

section Change

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]

/-- A subgroup of a second countable group is second countable. -/
private local instance subgroupSecondCountable (K : Subgroup G) : SecondCountableTopology K :=
  TopologicalSpace.secondCountableTopology_induced _ G Subtype.val

/-- **Change of Haar measures for compatible quotient integration.** Let `H` be a closed
subgroup of a second countable locally compact group `G`, `μG, μG'` Haar measures on `G` and
`μH, μH'` Haar measures on `H` that are right invariant. If `ν` is compatible with `(μG, μH)`
and `ν'` with `(μG', μH')`, then `ν' = (c(μG', μG) / c(μH', μH)) • ν`. -/
theorem IsCompatible.haar_change (hH : IsClosed (H : Set G)) {μG μG' : Measure G}
    {μH μH' : Measure H} [μG.IsHaarMeasure] [μG'.IsHaarMeasure] [μH.IsHaarMeasure]
    [μH'.IsHaarMeasure] [μH.IsMulRightInvariant] [μH'.IsMulRightInvariant]
    {ν ν' : Measure (LeftQuotient H)} (h : IsCompatible H μG μH ν)
    (h' : IsCompatible H μG' μH' ν') :
    ν' = (haarScalarFactor μG' μG / haarScalarFactor μH' μH) • ν := by
  have hs := h.smul_smul (haarScalarFactor_pos_of_isHaarMeasure μG' μG).ne'
    (haarScalarFactor_pos_of_isHaarMeasure μH' μH).ne'
  have hs' := hs.congr_measures (isMulLeftInvariant_eq_smul μG' μG).symm
    (isMulLeftInvariant_eq_smul μH' μH).symm
  exact h'.unique hH hs'

/-- **Change of Haar measures in a quotient integral**: in the situation of
`IsCompatible.haar_change`, `∫ φ dν' = (c(μG', μG) / c(μH', μH)) * ∫ φ dν` for every function
`φ` on `H \ G`. -/
theorem IsCompatible.integral_haar_change (hH : IsClosed (H : Set G)) {μG μG' : Measure G}
    {μH μH' : Measure H} [μG.IsHaarMeasure] [μG'.IsHaarMeasure] [μH.IsHaarMeasure]
    [μH'.IsHaarMeasure] [μH.IsMulRightInvariant] [μH'.IsMulRightInvariant]
    {ν ν' : Measure (LeftQuotient H)} (h : IsCompatible H μG μH ν)
    (h' : IsCompatible H μG' μH' ν') (φ : LeftQuotient H → ℂ) :
    ∫ q, φ q ∂ν' =
      ((haarScalarFactor μG' μG : ℂ) / haarScalarFactor μH' μH) * ∫ q, φ q ∂ν := by
  rw [h.haar_change hH h', integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
    NNReal.coe_div, Complex.ofReal_div]

omit [BorelSpace (LeftQuotient H)] in
/-- **Transport of compatible quotient measures.** If `ν` is compatible with `(μG, μH)`, then
`(c(μG', μG) / c(μH', μH)) • ν` is compatible with `(μG', μH')`. -/
theorem IsCompatible.of_haar_change {μG μG' : Measure G} {μH μH' : Measure H}
    [μG.IsHaarMeasure] [μG'.IsHaarMeasure] [μH.IsHaarMeasure] [μH'.IsHaarMeasure]
    [μH.IsMulRightInvariant] [μH'.IsMulRightInvariant] {ν : Measure (LeftQuotient H)}
    (h : IsCompatible H μG μH ν) :
    IsCompatible H μG' μH' ((haarScalarFactor μG' μG / haarScalarFactor μH' μH) • ν) :=
  (h.smul_smul (haarScalarFactor_pos_of_isHaarMeasure μG' μG).ne'
    (haarScalarFactor_pos_of_isHaarMeasure μH' μH).ne').congr_measures
    (isMulLeftInvariant_eq_smul μG' μG).symm (isMulLeftInvariant_eq_smul μH' μH).symm

/-- In a second countable locally compact group, if one Haar measure is right invariant then
every Haar measure is. -/
theorem isMulRightInvariant_of_haar {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [LocallyCompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] (μ₀ μ : Measure K) [μ₀.IsHaarMeasure] [μ.IsHaarMeasure]
    [μ₀.IsMulRightInvariant] : μ.IsMulRightInvariant := by
  rw [isMulLeftInvariant_eq_smul μ μ₀]
  infer_instance

/-- **Existence of compatible quotient measures under the modular hypotheses.** If `G` is
Hausdorff and some Haar measure on `G` and some Haar measure on the closed subgroup `H` are
right invariant (that is, `G` and `H` are unimodular), then every pair of Haar measures
`(μG, μH)` has a compatible quotient measure. -/
theorem exists_isCompatible [T2Space G] (hH : IsClosed (H : Set G)) (μG₀ : Measure G)
    (μH₀ : Measure H) [μG₀.IsHaarMeasure] [μH₀.IsHaarMeasure] [μG₀.IsMulRightInvariant]
    [μH₀.IsMulRightInvariant] (μG : Measure G) (μH : Measure H) [μG.IsHaarMeasure]
    [μH.IsHaarMeasure] :
    haveI := isMulRightInvariant_of_haar μH₀ μH
    ∃ ν : Measure (LeftQuotient H), IsCompatible H μG μH ν := by
  have := isMulRightInvariant_of_haar μH₀ μH
  have := isMulRightInvariant_of_haar μG₀ (haar : Measure G)
  have := isMulRightInvariant_of_haar μH₀ (haar : Measure H)
  obtain ⟨ν₀, hν₀⟩ := compatibleMeasureExists H hH (haar : Measure G) (haar : Measure H)
  exact ⟨_, hν₀.of_haar_change⟩

end Change

end Langlands.QuotientIntegration

namespace Langlands.HarmonicAnalysis.HaarLine

open Langlands.QuotientIntegration

/-! ## The quotient line -/

section Line

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (H : Subgroup G) [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]

/-- **The line of quotient measures** on `H \ G`: `Mes G ⊗ Mes(H)^*`. -/
abbrev QuotLine := Mes G ⊗[ℂ] Dual H

/-- The vector of the quotient line attached to Haar measures `μG` on `G` and `μH` on `H`. -/
def quotVec (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure] :
    QuotLine G H :=
  vec G μG ⊗ₜ dualVec H μH

/-- The coordinate isomorphism of the quotient line attached to `(μG, μH)`. -/
def quotCoord (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure] :
    QuotLine G H ≃ₗ[ℂ] ℂ :=
  (TensorProduct.congr (coord G μG) (dualCoord H μH)).trans (TensorProduct.lid ℂ ℂ)

variable {G H}

@[simp] theorem quotCoord_tmul (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H)
    [μH.IsHaarMeasure] (x : Mes G) (l : Dual H) :
    quotCoord G H μG μH (x ⊗ₜ l) = coord G μG x * l (vec H μH) := by
  simp [quotCoord]

@[simp] theorem quotCoord_quotVec_self (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H)
    [μH.IsHaarMeasure] : quotCoord G H μG μH (quotVec G H μG μH) = 1 := by
  simp [quotVec]

theorem quotCoord_symm_apply (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H)
    [μH.IsHaarMeasure] (c : ℂ) : (quotCoord G H μG μH).symm c = c • quotVec G H μG μH := by
  apply (quotCoord G H μG μH).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, quotCoord_quotVec_self, smul_eq_mul, mul_one]

omit [LocallyCompactSpace G] in
/-- **Transition law for quotient vectors**:
`quotVec μG' μH' = (c(μG', μG) / c(μH', μH)) • quotVec μG μH`. -/
theorem quotVec_eq_smul (μG' μG : Measure G) [μG.IsHaarMeasure] [μG'.IsHaarMeasure]
    (μH' μH : Measure H) [μH.IsHaarMeasure] [μH'.IsHaarMeasure] :
    quotVec G H μG' μH' =
      ((haarScalarFactor μG' μG : ℂ) / haarScalarFactor μH' μH) • quotVec G H μG μH := by
  rw [quotVec, quotVec, vec_eq_smul G μG' μG, dualVec_eq_inv_smul H μH' μH,
    TensorProduct.smul_tmul_smul, div_eq_mul_inv]

/-- **Transition law for quotient coordinates**:
`quotCoord μG μH x = (c(μG', μG) / c(μH', μH)) * quotCoord μG' μH' x`. -/
theorem quotCoord_eq_mul (μG' μG : Measure G) [μG.IsHaarMeasure] [μG'.IsHaarMeasure]
    (μH' μH : Measure H) [μH.IsHaarMeasure] [μH'.IsHaarMeasure] (x : QuotLine G H) :
    quotCoord G H μG μH x =
      ((haarScalarFactor μG' μG : ℂ) / haarScalarFactor μH' μH) * quotCoord G H μG' μH' x := by
  conv_lhs => rw [← (quotCoord G H μG' μH').symm_apply_apply x, quotCoord_symm_apply,
    quotVec_eq_smul μG' μG μH' μH, smul_smul, map_smul, quotCoord_quotVec_self, smul_eq_mul,
    mul_one, mul_comm]

/-- The quotient line is one-dimensional. -/
theorem finrank_quotLine : Module.finrank ℂ (QuotLine G H) = 1 :=
  (quotCoord G H (haar : Measure G) (haar : Measure H)).finrank_eq.trans (Module.finrank_self ℂ)

variable [MeasurableSpace (LeftQuotient H)]

/-- Integration over `H \ G` as a functional on the quotient line, read in a triple
`(μG, μH, ν)`: `x ↦ quotCoord μG μH x * ∫ φ dν`. -/
def quotIntegralOf (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure]
    (ν : Measure (LeftQuotient H)) (φ : LeftQuotient H → ℂ) : Module.Dual ℂ (QuotLine G H) :=
  (∫ q, φ q ∂ν) • (quotCoord G H μG μH).toLinearMap

theorem quotIntegralOf_apply (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H)
    [μH.IsHaarMeasure] (ν : Measure (LeftQuotient H)) (φ : LeftQuotient H → ℂ)
    (x : QuotLine G H) :
    quotIntegralOf μG μH ν φ x = (∫ q, φ q ∂ν) * quotCoord G H μG μH x := rfl

@[simp] theorem quotIntegralOf_quotVec (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H)
    [μH.IsHaarMeasure] (ν : Measure (LeftQuotient H)) (φ : LeftQuotient H → ℂ) :
    quotIntegralOf μG μH ν φ (quotVec G H μG μH) = ∫ q, φ q ∂ν := by
  rw [quotIntegralOf_apply, quotCoord_quotVec_self, mul_one]

variable [SecondCountableTopology G] [BorelSpace (LeftQuotient H)]

/-- **Independence of the quotient integral.** For two compatible triples `(μG, μH, ν)` and
`(μG', μH', ν')` the functionals `quotIntegralOf` agree, for every function `φ` on `H \ G`. -/
theorem quotIntegralOf_eq (hH : IsClosed (H : Set G)) {μG μG' : Measure G}
    {μH μH' : Measure H} [μG.IsHaarMeasure] [μG'.IsHaarMeasure] [μH.IsHaarMeasure]
    [μH'.IsHaarMeasure] [μH.IsMulRightInvariant] [μH'.IsMulRightInvariant]
    {ν ν' : Measure (LeftQuotient H)} (h : IsCompatible H μG μH ν)
    (h' : IsCompatible H μG' μH' ν') (φ : LeftQuotient H → ℂ) :
    quotIntegralOf μG' μH' ν' φ = quotIntegralOf μG μH ν φ := by
  refine LinearMap.ext fun x => ?_
  have hb : (haarScalarFactor μH' μH : ℂ) ≠ 0 := haarScalarFactor_ne_zero H μH' μH
  rw [quotIntegralOf_apply, quotIntegralOf_apply, h.haar_change hH h',
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
    quotCoord_eq_mul μG' μG μH' μH x, NNReal.coe_div, Complex.ofReal_div]
  ring

/-- **Quotient integration in the line**: for a compatible triple `(μG, μH, ν)`, the functional
`quotIntegralOf μG μH ν φ` takes the value `∫ φ dν` at `quotVec μG μH`, and the same value at
`quotVec μG' μH'` as the functional of any other compatible triple. -/
theorem quotIntegralOf_quotVec_of_isCompatible (hH : IsClosed (H : Set G))
    {μG μG' : Measure G} {μH μH' : Measure H} [μG.IsHaarMeasure] [μG'.IsHaarMeasure]
    [μH.IsHaarMeasure] [μH'.IsHaarMeasure] [μH.IsMulRightInvariant] [μH'.IsMulRightInvariant]
    {ν ν' : Measure (LeftQuotient H)} (h : IsCompatible H μG μH ν)
    (h' : IsCompatible H μG' μH' ν') (φ : LeftQuotient H → ℂ) :
    quotIntegralOf μG μH ν φ (quotVec G H μG' μH') = ∫ q, φ q ∂ν' := by
  rw [← quotIntegralOf_eq hH h h' φ, quotIntegralOf_quotVec]

variable [T2Space G]

/-- **The canonical quotient integral** over `H \ G`, under the modular hypotheses: `H` is
closed and the reference Haar measures `haar` of `G` and of `H` are right invariant. It is the
functional `quotIntegralOf` of the reference Haar measures and a compatible quotient measure
for them (which exists by `Langlands.QuotientIntegration.compatibleMeasureExists`); by
`quotIntegral_quotVec` it does not depend on these choices. -/
def quotIntegral (hH : IsClosed (H : Set G)) [IsMulRightInvariant (haar : Measure G)]
    [IsMulRightInvariant (haar : Measure H)] (φ : LeftQuotient H → ℂ) :
    Module.Dual ℂ (QuotLine G H) :=
  quotIntegralOf (haar : Measure G) (haar : Measure H)
    (compatibleMeasureExists H hH (haar : Measure G) (haar : Measure H)).choose φ

/-- **The canonical quotient integral read in any compatible triple**: for Haar measures `μG`,
`μH` (with `μH` right invariant) and a compatible quotient measure `ν`,
`quotIntegral φ (quotVec μG μH) = ∫ φ dν`. -/
theorem quotIntegral_quotVec (hH : IsClosed (H : Set G)) [IsMulRightInvariant (haar : Measure G)]
    [IsMulRightInvariant (haar : Measure H)] {μG : Measure G} {μH : Measure H}
    [μG.IsHaarMeasure] [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    {ν : Measure (LeftQuotient H)} (h : IsCompatible H μG μH ν) (φ : LeftQuotient H → ℂ) :
    quotIntegral hH φ (quotVec G H μG μH) = ∫ q, φ q ∂ν :=
  quotIntegralOf_quotVec_of_isCompatible hH
    (compatibleMeasureExists H hH (haar : Measure G) (haar : Measure H)).choose_spec h φ

/-- The canonical quotient integral equals `quotIntegralOf` of any compatible triple. -/
theorem quotIntegral_eq (hH : IsClosed (H : Set G)) [IsMulRightInvariant (haar : Measure G)]
    [IsMulRightInvariant (haar : Measure H)] {μG : Measure G} {μH : Measure H}
    [μG.IsHaarMeasure] [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    {ν : Measure (LeftQuotient H)} (h : IsCompatible H μG μH ν) (φ : LeftQuotient H → ℂ) :
    quotIntegral hH φ = quotIntegralOf μG μH ν φ :=
  quotIntegralOf_eq hH h
    (compatibleMeasureExists H hH (haar : Measure G) (haar : Measure H)).choose_spec φ

/-- **The Weil formula in the line.** For Haar measures `μG`, `μH` (with `μH` right invariant)
and a compactly supported continuous `f` on `G`, the canonical quotient integral of the fiber
average of `f` for `μH`, evaluated at `quotVec μG μH`, is `∫ f dμG`. -/
theorem quotIntegral_quotientAverage (hH : IsClosed (H : Set G))
    [IsMulRightInvariant (haar : Measure G)] [IsMulRightInvariant (haar : Measure H)]
    (μG : Measure G) (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure]
    [μH.IsMulRightInvariant] (f : G → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    quotIntegral hH (quotientAverage H μH f) (quotVec G H μG μH) = ∫ g, f g ∂μG := by
  obtain ⟨ν, hν⟩ := exists_isCompatible hH (haar : Measure G) (haar : Measure H) μG μH
  rw [quotIntegral_quotVec hH hν, hν.integral_formula f hf hfc]

end Line

end Langlands.HarmonicAnalysis.HaarLine
