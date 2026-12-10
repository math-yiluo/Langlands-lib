import Langlands.Global.RankinSelberg.RealMatrixNormalizedGrowth
import Langlands.Representation.Archimedean.RealLeviTwoBlock
import Langlands.Representation.GodementJacquet.RegularMatrixHaarDensity

/-!
# Entire normalization of the real determinant distribution

The determinant distribution with either real sign character has an entire
normalization on Schwartz tests by a product of consecutive reciprocal real
Tate Gamma factors.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Topology
open scoped ContDiff ENNReal Matrix.Norms.Operator NNReal SchwartzMap

namespace Langlands.GodementJacquet

open Langlands.Archimedean Langlands.Archimedean.RealJacquetFrobenius
open Langlands.GeneralLinear Langlands.Global.RankinSelbergGlobal
open Langlands.LocalFactor.Archimedean Langlands.RankinSelberg.GLDeterminantDensity
open ArchimedeanDeterminantTheta ArchimedeanLocal ArchimedeanMellinPair RealSquareFourier
open Complex (Gammaℝ)

local instance realDeterminantGLMeasurable (n : ℕ) :
    MeasurableSpace (GeneralLinear n ℝ) := borel _
local instance realDeterminantGLBorel (n : ℕ) :
    BorelSpace (GeneralLinear n ℝ) := ⟨rfl⟩
local instance realDeterminantGLSecondCountable (n : ℕ) :
    SecondCountableTopology (GeneralLinear n ℝ) :=
  Units.isOpenEmbedding_val.isInducing.secondCountableTopology

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "Gₙ" => GeneralLinear n ℝ

/-- The real sign weight times the absolute determinant to a complex power,
extended by zero at singular matrices. -/
def realDeterminantWeight (e : Fin 2) (z : ℂ) (X : Mat) : ℂ :=
  if X.det = 0 then 0 else charFun e z X.det

/-- The additive determinant integral against a Schwartz test is entire after
multiplication by reciprocal real Gamma factors with shifts `1, …, n` and the
common sign parity shift. -/
def RealDeterminantContinuationStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (μ : Measure (Matrix (Fin n) (Fin n) ℝ)) [μ.IsAddHaarMeasure]
    (Φ : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) (e : Fin 2),
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, 0 < z.re →
      Integrable (fun X => Φ X * realDeterminantWeight e z X) μ ∧
      H z = (∏ j : Fin n, (Gammaℝ (z + ((j : ℕ) : ℂ) + 1 + (e.val : ℂ)))⁻¹) *
        ∫ X, Φ X * realDeterminantWeight e z X ∂μ

private theorem map_real_smul_volume {a : ℝ} (ha : a ≠ 0) :
    (volume : Measure ℝ).map (fun x => a * x) = ‖a‖₊⁻¹ • (volume : Measure ℝ) := by
  change (volume : Measure ℝ).map (fun x => a • x) = _
  rw [Measure.map_addHaar_smul volume ha, Module.finrank_self, pow_one, abs_inv]
  rw [← Real.norm_eq_abs, ← coe_nnnorm, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]
  rfl

private theorem realWeightedRestriction_isHaar (μ : Measure Mat) [μ.IsAddHaarMeasure] :
    (weightedRestriction n (nnnormHom : ℝ →*₀ ℝ≥0) μ).IsHaarMeasure := by
  let : LocallyCompactSpace Mat := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
  let : LocallyCompactSpace Gₙ := Units.isOpenEmbedding_val.locallyCompactSpace
  apply weightedRestriction_isHaar n nnnormHom continuous_nnnorm μ
  intro g
  have h := HarmonicAnalysis.haarMeasure_map_rectangular (volume : Measure ℝ)
    (nnnormHom : ℝ →*₀ ℝ≥0) (fun _ ha => map_real_smul_volume ha) μ g.val (1 : Mat)
    g.det_ne_zero (by simp)
  simpa only [Matrix.mul_one, Matrix.det_one, map_one, one_pow, mul_one, Fintype.card_fin,
    weight_eq, inv_pow] using h

private def signDet (e : Fin 2) (g : Gₙ) : ℂ := charFun e 0 g.val.det

private theorem continuous_signDet (e : Fin 2) : Continuous (signDet (n := n) e) := by
  have hd : Continuous (fun g : Gₙ => g.val.det) :=
    (RealPrincipalSeriesDuality.contDiff_det ∞).continuous.comp Units.continuous_val
  exact continuous_iff_continuousAt.mpr fun g =>
    (contDiffAt_charFun e 0 g.det_ne_zero).continuousAt.comp
      (f := fun h : Gₙ => h.val.det) (x := g) hd.continuousAt

private theorem signDet_mem_principalSeries (e : Fin 2) :
    signDet (n := n) e ∈ principalSeries ℝ n (posChar (n := n) (fun _ => 0) (fun _ => e)) := by
  constructor
  · apply contMDiff_of_contDiffOn (ψ := fun X : Mat => charFun e 0 X.det) ?_ (fun _ => rfl)
    intro X hX
    have hdet := (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det X).mp hX))
    have hd : ContDiff ℝ ∞ (fun Y : Mat => Y.det) := RealPrincipalSeriesDuality.contDiff_det ∞
    exact ((contDiffAt_charFun e 0 hdet).comp X hd.contDiffAt).contDiffWithinAt
  · intro a u g
    rw [RealJacquetFrobenius.principalSeriesCharacter_eq]
    change charFun e 0 _ = diagChar (fun _ => 0) (fun _ => e) _ * charFun e 0 _
    rw [RealLeviTwoBlock.det_diagonalUnits_mul, charFun_mul, diagChar]
    simp only [Matrix.diagonal_apply_eq]
    let χ : ℝ →* ℂ := {
      toFun := RealJacquetFrobenius.charFun e 0
      map_one' := charFun_one e 0
      map_mul' := charFun_mul e 0 }
    exact congrArg (· * charFun e 0 g.val.det) (map_prod χ (fun i : Fin n => (a i : ℝ)) Finset.univ)

private theorem norm_signDet (e : Fin 2) (g : Gₙ) : ‖signDet e g‖ = 1 := by
  have hdet : g.val.det ≠ 0 := g.det_ne_zero
  rw [signDet, RealJacquetFrobenius.charFun, Complex.cpow_zero, mul_one, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_abs, div_self (abs_ne_zero.mpr hdet), one_pow]

variable {r : ℕ}
local notation "G" => GeneralLinear (r + 1) ℝ
local notation "M" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ

private def squareParameter (r : ℕ) (z : ℂ) : ℂ := z + 1 + (r : ℂ) / 2

private theorem squareParameter_re (r : ℕ) (z : ℂ) :
    (squareParameter r z).re = z.re + (r : ℝ) + 1 - (r : ℝ) / 2 := by
  have hhalf : ((r : ℂ) / 2).re = (r : ℝ) / 2 := by
    rw [show (r : ℂ) / 2 = (((r : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  simp only [squareParameter, Complex.add_re, Complex.one_re, hhalf]
  ring

private theorem signDet_convergence (ν : Measure G) [ν.IsHaarMeasure] (e : Fin 2)
    (Φ : 𝓢(M, ℂ)) :
    let T : ℝ := ((r + 1 : ℕ) : ℝ) - (r : ℝ) / 2
    ∀ t : ℝ, T ≤ t →
      Integrable (fun g => ‖realMatrixBaseKernel (signDet e) Φ g‖ * realMatrixDetScale g ^ t) ν ∧
      Integrable (fun g => ‖realMatrixBaseKernel (signDet e ∘ inverseTranspose (r + 1) ℝ)
        (matrixTransform 1 Φ) g‖ * realMatrixDetScale g ^ t) ν := by
  intro T t ht
  have hf := continuous_signDet (n := r + 1) e
  have hb (g : G) : ‖signDet e g‖ ≤ (1 : ℝ) * realMatrixHeight g ^ (0 : ℕ) := by
    simp [norm_signDet]
  have hd : Continuous (signDet e ∘ inverseTranspose (r + 1) ℝ) :=
    hf.comp (continuous_inverseTranspose _ _)
  have hbd (g : G) : ‖(signDet e ∘ inverseTranspose (r + 1) ℝ) g‖ ≤
      (1 : ℝ) * realMatrixHeight g ^ (0 : ℕ) := by simp [norm_signDet]
  have hbound : (r : ℝ) + 1 + 2 * (0 : ℕ) ≤ t + (r : ℝ) / 2 := by
    dsimp only [T] at ht
    push_cast at ht ⊢
    linarith
  exact ⟨integrable_realMatrixBaseKernel_power ν hf.measurable Φ zero_le_one hb hbound,
    integrable_realMatrixBaseKernel_power ν hd.measurable _ zero_le_one hbd hbound⟩

private theorem signDet_normalizedZeta (ν : Measure G) [ν.IsHaarMeasure] (e : Fin 2)
    (Φ : 𝓢(M, ℂ)) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, 0 < z.re →
      H z = (∏ j : Fin (r + 1), (Gammaℝ (z + ((j : ℕ) : ℂ) + 1 + (e.val : ℂ)))⁻¹) *
        realMatrixZeta ν (signDet e) Φ (squareParameter r z) := by
  let K := unitaryCompact ℝ (r + 1)
  let : CompactSpace K := RealPrincipalSeriesDuality.compactSpace_unitaryCompact _
  let κ : Measure K := Measure.haarMeasure ⊤
  let : κ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  let : IsFiniteMeasure κ := inferInstance
  let E : Fin (r + 1) → Fin 2 := fun _ => e
  let U := expo (n := r + 1) (fun _ => 0)
  let f := signDet (n := r + 1) e
  let fd := f ∘ inverseTranspose (r + 1) ℝ
  let Φd := matrixTransform 1 Φ
  let T : ℝ := ((r + 1 : ℕ) : ℝ) - (r : ℝ) / 2
  have hP := signDet_mem_principalSeries (n := r + 1) e
  have hf : Continuous f := continuous_signDet e
  have hfd : Continuous fd := hf.comp (continuous_inverseTranspose _ _)
  have hconv := signDet_convergence ν e Φ
  have hθ (a : ℝ) (ha : 0 < a) :
      theta ν (realMatrixBaseKernel f Φ) realMatrixDetScale (detH E U) a =
        (a : ℂ) * theta ν (realMatrixBaseKernel fd Φd) realMatrixDetScale (detK E U) a⁻¹ :=
    realMatrix_theta_at_one ν κ (posChar (fun _ => 0) E) E U
      (posChar_apply (fun _ => 0) E) f hP Φ ha
      (integrable_realMatrix_theta_kernel ν hf Φ (detH E U) (measurable_detH E U)
        (rapidDecay_detH E U) ha (hconv T le_rfl).1)
      (integrable_realMatrix_theta_kernel ν hfd Φd (detK E U) (measurable_detK E U)
        (rapidDecay_detK E U) (inv_pos.mpr ha) (hconv T le_rfl).2)
  obtain ⟨H, _, hH, _, _, _, hvalue, _, _⟩ := mellinPairPowerNormalizedGrowth ν ν
    (realMatrixBaseKernel f Φ) realMatrixDetScale (realMatrixBaseKernel fd Φd) realMatrixDetScale
    (detH E U) (detK E U) T (r + 1) (torusEpsilon E) (fun s => (torusL E U s)⁻¹)
    (fun s => (torusL E (-U) s)⁻¹)
    (measurable_realMatrixBaseKernel hf Φ.continuous).aestronglyMeasurable
    (measurable_realMatrixBaseKernel hfd Φd.continuous).aestronglyMeasurable
    measurable_realMatrixDetScale measurable_realMatrixDetScale realMatrixDetScale_pos
    realMatrixDetScale_pos (measurable_detH E U) (measurable_detK E U) (rapidDecay_detH E U)
    (rapidDecay_detK E U) (fun t ht => (hconv t ht).1) (fun t ht => (hconv t ht).2)
    hθ (torusEpsilon_ne_zero E) (mellin_detH E U) (mellin_detK E U)
    (stripGrowth_torusL_inv E U) (stripGrowth_torusL_inv E (-U))
  refine ⟨H ∘ squareParameter r, hH.comp (by unfold squareParameter; fun_prop), fun z hz => ?_⟩
  have hzT : T ≤ (squareParameter r z).re := by
    rw [squareParameter_re]
    dsimp [T]
    push_cast
    linarith
  have hgamma : (torusL E U (squareParameter r z))⁻¹ =
      ∏ j : Fin (r + 1), (Gammaℝ (z + ((j : ℕ) : ℂ) + 1 + (e.val : ℂ)))⁻¹ := by
    rw [torusL, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 2
    simp only [E, U, squareParameter, expo, Nat.cast_add, Nat.cast_one]
    ring
  simpa only [Function.comp_apply, realMatrixZeta, realMatrixZetaKernel_eq, hgamma] using
    hvalue (squareParameter r z) hzT

private theorem zetaKernel_signDet (e : Fin 2) (Φ : 𝓢(M, ℂ)) (z : ℂ) (g : G) :
    realMatrixZetaKernel (signDet e) Φ (squareParameter r z) g =
      (matrixDeterminantPower (r + 1) (nnnormHom : ℝ →*₀ ℝ≥0) g.val : ℂ) *
        (Φ g.val * realDeterminantWeight e z g.val) := by
  have hdet : g.val.det ≠ 0 := g.det_ne_zero
  rw [realMatrixZetaKernel, realDetPower_eq_cpow, mul_assoc, signDet,
    charFun_mul_cpow _ _ _ hdet, zero_add, realDeterminantWeight, ite_eq_right hdet]
  rw [show squareParameter r z + (r : ℂ) / 2 = z + ((r + 1 : ℕ) : ℂ) by
    simp only [squareParameter, Nat.cast_add, Nat.cast_one]
    ring, ← charFun_mul_cpow _ _ _ hdet, Complex.cpow_natCast]
  simp only [matrixDeterminantPower, forwardWeight, NNReal.coe_pow, nnnormHom_apply,
    coe_nnnorm, Real.norm_eq_abs, Complex.ofReal_pow]
  ring

private theorem integral_zetaKernel_signDet (μ : Measure M) (e : Fin 2) (Φ : 𝓢(M, ℂ)) (z : ℂ)
    (hI : Integrable (realMatrixZetaKernel (signDet e) Φ (squareParameter r z))
      (weightedRestriction (r + 1) (nnnormHom : ℝ →*₀ ℝ≥0) μ)) :
    Integrable (fun X => Φ X * realDeterminantWeight e z X) μ ∧
    realMatrixZeta (weightedRestriction (r + 1) (nnnormHom : ℝ →*₀ ℝ≥0) μ)
      (signDet e) Φ (squareParameter r z) = ∫ X, Φ X * realDeterminantWeight e z X ∂μ := by
  let Φz (X : M) := Φ X * realDeterminantWeight e z X
  let χ : ℝ →*₀ ℝ≥0 := nnnormHom
  have hzero (X : M) (hX : ¬ IsUnit X) : Φz X = 0 := by
    have hd : X.det = 0 := by
      simpa only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff] using hX
    simp [Φz, realDeterminantWeight, hd]
  have hI' := (integrable_weightedRestriction_iff (r + 1) χ continuous_nnnorm μ
    (fun X => (matrixDeterminantPower (r + 1) χ X : ℂ) * Φz X)).mp
    (hI.congr (Filter.Eventually.of_forall (zetaKernel_signDet e Φ z)))
  refine ⟨?_, ?_⟩
  · have hrestrict : IntegrableOn Φz (range (Units.val : G → M)) μ := by
      apply hI'.congr
      filter_upwards [ae_restrict_mem ((RankinSelberg.isOpenEmbedding_generalLinear_val
        (K := ℝ) (r + 1)).isOpen_range.measurableSet)] with X hX
      obtain ⟨g, rfl⟩ := hX
      have hdet : χ g.val.det ≠ 0 := by
        simpa [χ] using Matrix.GeneralLinearGroup.det_ne_zero g
      have hpow : (((χ g.val.det) ^ (r + 1) : ℝ≥0) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (pow_ne_zero _ hdet))
      simp only [matrixWeight, matrixDeterminantPower, forwardWeight, NNReal.smul_def,
        Complex.real_smul, ← mul_assoc, inv_pow, NNReal.coe_inv, Complex.ofReal_inv,
        inv_mul_cancel₀ hpow, one_mul]
    exact hrestrict.integrable_of_forall_notMem_eq_zero fun X hX =>
      hzero X (fun ⟨g, hg⟩ => hX ⟨g, hg⟩)
  · simpa only [realMatrixZeta, zetaKernel_signDet] using
      integral_matrixDeterminantPower (r + 1) χ continuous_nnnorm μ Φz hzero

theorem realDeterminantContinuation : RealDeterminantContinuationStatement := by
  intro n hn μ _ Φ e
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let ν := weightedRestriction (r + 1) (nnnormHom : ℝ →*₀ ℝ≥0) μ
  let : ν.IsHaarMeasure := realWeightedRestriction_isHaar μ
  obtain ⟨H, hH, heq⟩ := signDet_normalizedZeta ν e Φ
  refine ⟨H, hH, fun z hz => ?_⟩
  have hT : ((r + 1 : ℕ) : ℝ) - (r : ℝ) / 2 ≤ (squareParameter r z).re := by
    rw [squareParameter_re]
    push_cast
    linarith
  have hnorm := (signDet_convergence ν e Φ (squareParameter r z).re hT).1
  have hm : AEStronglyMeasurable (realMatrixZetaKernel (signDet e) Φ (squareParameter r z)) ν := by
    rw [funext (realMatrixZetaKernel_eq (signDet e) Φ (squareParameter r z))]
    exact ((measurable_realMatrixBaseKernel (continuous_signDet e) Φ.continuous).mul
      ((Complex.measurable_ofReal.comp measurable_realMatrixDetScale).pow_const _)).aestronglyMeasurable
  have hI : Integrable (realMatrixZetaKernel (signDet e) Φ (squareParameter r z)) ν := by
    refine (integrable_norm_iff hm).mp ?_
    simpa only [realMatrixZetaKernel_eq, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (realMatrixDetScale_pos _)] using hnorm
  obtain ⟨hadditive, hzeta⟩ := integral_zetaKernel_signDet μ e Φ z hI
  exact ⟨hadditive, (heq z hz).trans (congrArg (_ * ·) hzeta)⟩

end Langlands.GodementJacquet
