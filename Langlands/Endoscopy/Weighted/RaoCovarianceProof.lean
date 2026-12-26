import Langlands.Endoscopy.Weighted.RaoCovariance
import Langlands.HarmonicAnalysis.HaarAbsoluteValueComparison
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof

/-!
# Proof of the relative invariance of the square root density

`raoCovariance` proves `RaoCovarianceStatement`. The determinant of the change of basis
`Wᵀ b(Tx) W = b(x)` gives `d(x) = |det W|_F d(Tx)` for `d = raoDensity O P`, on `O` and,
since `T` is injective with `T '' O = O`, outside `O`. Pushing `d(x) dx` forward by `T`
multiplies it by `|det W|_F |det T|_F⁻¹ = Δ_Q(q)`; on `O` the map `ξ ∘ T` is `ξ` followed by
conjugation by `q`, which gives the covariance of `ξ_* ν`. Finiteness on compact sets,
sigma finiteness, nonvanishing and concentration on `O` follow from the continuity of the
square root of the absolute polynomial value.
-/

noncomputable section
open Classical MeasureTheory Langlands.LocalField Langlands.HarmonicAnalysis
open scoped Matrix ENNReal NNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t w z

namespace RaoCovariance

/-- Pushing a density composed with a measurable map forward by that map. -/
theorem map_withDensity_comp {X : Type*} [MeasurableSpace X] (μ : Measure X) {e : X → X}
    (he : Measurable e) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ e)).map e = (μ.map e).withDensity f := by
  ext s hs
  rw [Measure.map_apply he hs, withDensity_apply _ (he hs), withDensity_apply _ hs,
    setLIntegral_map hs hf he]
  rfl

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {α : Type}

/-- The square root of the absolute polynomial value, without the indicator of the domain. -/
def sqrtAbs (P : MvPolynomial α F) (x : α → F) : ℝ :=
  Real.sqrt (residueNormalizedAbsoluteValue F (MvPolynomial.eval x P))

/-- The square root of the absolute polynomial value is continuous. -/
theorem continuous_sqrtAbs [Fintype α] (P : MvPolynomial α F) : Continuous (sqrtAbs P) :=
  Real.continuous_sqrt.comp
    ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
      (MvPolynomial.continuous_eval P))

/-- `raoDensity` is the indicator of `O` times the square root of the absolute value. -/
theorem raoDensity_eq (O : Set (α → F)) (P : MvPolynomial α F) :
    raoDensity O P = O.indicator fun x => ENNReal.ofReal (sqrtAbs P x) := rfl

/-- The density on the domain. -/
theorem raoDensity_of_mem {O : Set (α → F)} (P : MvPolynomial α F) {x : α → F} (hx : x ∈ O) :
    raoDensity O P x = ENNReal.ofReal (sqrtAbs P x) :=
  Set.indicator_of_mem hx _

/-- The density vanishes off the domain. -/
theorem raoDensity_of_notMem {O : Set (α → F)} (P : MvPolynomial α F) {x : α → F}
    (hx : x ∉ O) : raoDensity O P x = 0 :=
  Set.indicator_of_notMem hx _

/-- The density is finite everywhere. -/
theorem raoDensity_ne_top (O : Set (α → F)) (P : MvPolynomial α F) (x : α → F) :
    raoDensity O P x ≠ ∞ := by
  by_cases hx : x ∈ O
  · rw [raoDensity_of_mem P hx]
    exact ENNReal.ofReal_ne_top
  · rw [raoDensity_of_notMem P hx]
    exact ENNReal.zero_ne_top

/-- The density is supported in the domain. -/
theorem mem_of_raoDensity_ne_zero {O : Set (α → F)} (P : MvPolynomial α F) {x : α → F}
    (hx : raoDensity O P x ≠ 0) : x ∈ O := by
  by_contra h
  exact hx (raoDensity_of_notMem P h)

end RaoCovariance

open RaoCovariance in
/-- **Relative invariance of the square root density.** -/
theorem raoCovariance : RaoCovarianceStatement.{t, w, z} := by
  intro M _ _ _ _ Y _ _ _ C hC Q hQ F _ _ _ _ α _ dx _ O P ξ hO hP hξ hA ν
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have := GeneralLocalField.secondCountableTopology F
  let : LocallyCompactSpace Q := hQ.locallyCompactSpace
  have hν : ν = dx.withDensity (raoDensity O P) := rfl
  have hdm : Measurable (raoDensity O P) := by
    rw [raoDensity_eq]
    exact (ENNReal.continuous_ofReal.comp (continuous_sqrtAbs P)).measurable.indicator
      hO.measurableSet
  have hle : raoDensity O P ≤ fun x => ENNReal.ofReal (sqrtAbs P x) := by
    rw [raoDensity_eq]
    exact Set.indicator_le_self _ _
  have hconc : ∀ᵐ x ∂ν, x ∈ O :=
    (ae_withDensity_iff hdm).2 (ae_of_all _ fun x hx => mem_of_raoDensity_ne_zero P hx)
  refine ⟨?_, ?_, ?_, hconc, ?_⟩
  · -- sigma finiteness
    exact SigmaFinite.withDensity_of_ne_top' (raoDensity_ne_top O P)
  · -- finiteness on compact sets
    have : IsLocallyFiniteMeasure (dx.withDensity fun x => ENNReal.ofReal (sqrtAbs P x)) :=
      IsLocallyFiniteMeasure.withDensity_ofReal (continuous_sqrtAbs P)
    refine ⟨fun K hK => ?_⟩
    exact lt_of_le_of_lt (Measure.le_iff'.1 (withDensity_mono (ae_of_all _ hle)) K)
      hK.measure_lt_top
  · -- nonvanishing
    intro h0
    have hz := (withDensity_eq_zero_iff hdm.aemeasurable).1 h0
    obtain ⟨x₀, hx₀O, hx₀⟩ := hP
    have hU : IsOpen (O ∩ {x | MvPolynomial.eval x P ≠ 0}) :=
      hO.inter (isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const)
    have hpos : 0 < dx (O ∩ {x | MvPolynomial.eval x P ≠ 0}) :=
      hU.measure_pos dx ⟨x₀, hx₀O, hx₀⟩
    refine hpos.ne' (measure_mono_null (fun x hx => ?_) (ae_iff.1 hz))
    obtain ⟨hxO, hxP⟩ := hx
    change ¬ raoDensity O P x = 0
    rw [raoDensity_of_mem P hxO, ENNReal.ofReal_eq_zero, not_le, sqrtAbs, Real.sqrt_pos]
    exact (AbsoluteValue.pos_iff _).2 hxP
  · -- covariance
    intro q
    obtain ⟨ι, _, b, hb, hact⟩ := hA
    obtain ⟨T, W, hTO, hξT, hW, hΔ⟩ := hact q
    set a : ℝ≥0 := distribHaarChar F (LinearEquiv.det T) with ha_def
    have ha : (a : ℝ) = residueNormalizedAbsoluteValue F (LinearMap.det T.toLinearMap) := by
      rw [ha_def, ← LinearEquiv.coe_det, ← (haarAbsoluteValueComparison F).1,
        LinearHaarScaling.Internal.absE_units]
      rfl
    have ha0 : a ≠ 0 := (distribHaarChar_pos (A := F) (g := LinearEquiv.det T)).ne'
    set Δ : ℝ≥0 := Measure.modularCharacter q with hΔ_def
    have hWa : residueNormalizedAbsoluteValue F W.det = ((Δ * a : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_mul, ha, ← hΔ]
    have hTc : Continuous T := LinearMap.continuous_on_pi T.toLinearMap
    have hTm : Measurable T := hTc.measurable
    -- the pointwise transformation of the density
    have hpt : ∀ x, raoDensity O P x = ((Δ * a : ℝ≥0) : ℝ≥0∞) * raoDensity O P (T x) := by
      intro x
      by_cases hx : x ∈ O
      · have hTx : T x ∈ O := hTO ▸ ⟨x, hx, rfl⟩
        have hP' : MvPolynomial.eval x P = W.det ^ 2 * MvPolynomial.eval (T x) P := by
          rw [← hb x hx, ← hb (T x) hTx, ← hW x hx, Matrix.det_mul, Matrix.det_mul,
            Matrix.det_transpose]
          ring
        rw [raoDensity_of_mem P hx, raoDensity_of_mem P hTx, sqrtAbs, sqrtAbs, hP', map_mul,
          map_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
          ENNReal.ofReal_mul (by positivity), hWa, ENNReal.ofReal_coe_nnreal]
      · have hTx : T x ∉ O := by
          intro h
          rw [← hTO] at h
          obtain ⟨y, hy, hyx⟩ := h
          exact hx (T.injective hyx ▸ hy)
        rw [raoDensity_of_notMem P hx, raoDensity_of_notMem P hTx, mul_zero]
    have hfun : raoDensity O P = ((Δ * a : ℝ≥0) : ℝ≥0∞) • (raoDensity O P ∘ T) := funext hpt
    -- the transformation of the measure
    have hνT : ν.map T = ((Δ * a : ℝ≥0) : ℝ≥0∞) • ((a⁻¹ : ℝ≥0) : ℝ≥0∞) • ν := by
      rw [hν]
      conv_lhs => rw [hfun]
      rw [withDensity_smul _ (hdm.comp hTm), Measure.map_smul _ hTm.aemeasurable,
        map_withDensity_comp dx hTm hdm,
        map_linearEquiv_addHaar dx T, ← ha_def, ← Measure.coe_nnreal_smul,
        withDensity_smul_measure]
    have hconj : Measurable (C.conj q.val) :=
      (hC.continuous_right.comp ((hC.continuous_left.comp
        (continuous_const.prodMk continuous_id)).prodMk continuous_const)).measurable
    have hae : (C.conj q.val) ∘ ξ =ᵐ[ν] ξ ∘ T := by
      filter_upwards [hconc] with x hx
      exact (hξT x hx).symm
    rw [Measure.map_map hconj hξ, Measure.map_congr hae, ← Measure.map_map hξ hTm, hνT,
      Measure.map_smul _ hξ.aemeasurable, Measure.map_smul _ hξ.aemeasurable, smul_smul, ← ENNReal.coe_mul, mul_assoc,
      mul_inv_cancel₀ ha0, mul_one]

end Langlands.Endoscopy.Weighted.Unramified
