import Langlands.Covering.KazhdanPatterson.KPArchComplexPowerMatch
import Langlands.BaseChange.RegularSemisimpleOrbit

/-! # Positivity and detection by the complex linear tests -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.Analysis BaseChange TraceFormula QuotientIntegration JacquetLanglands
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical CompactlySupported Matrix.Norms.Operator
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

section Powers
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H] [SecondCountableTopology H]
  (m : Measure H) [IsHaarMeasure m] {f : C_c(H, ℂ)}
  (hf : ∀ x, 0 ≤ (f x).re ∧ (f x).im = 0)
local notation "Q" => compactlySupportedMulConvolutionPowers m f

include hf in
theorem powers_nonneg (j : ℕ) (x : H) : 0 ≤ (Q j x).re ∧ (Q j x).im = 0 := by
  induction j generalizing x with
  | zero => exact hf x
  | succ j ih =>
    have hi := integrable_compactlySupportedMulConvolution_integrand m f (Q j).continuous x
    rw [compactlySupportedMulConvolutionPowers, compactlySupportedMulConvolution_apply]
    constructor
    · refine le_trans (b := ∫ y, (f y * Q j (y⁻¹ * x)).re ∂m) ?_ (integral_re hi).le
      apply integral_nonneg
      intro y
      simp only [Pi.zero_apply, Complex.mul_re, (hf y).2, zero_mul, sub_zero]
      exact mul_nonneg (hf y).1 (ih _).1
    · refine (integral_im hi).symm.trans ?_
      change (∫ y, (f y * Q j (y⁻¹ * x)).im ∂m) = 0
      simp [Complex.mul_im, (hf _).2, (ih _).2]

include hf in
theorem powers_pos (h1 : 0 < (f 1).re) {x : H} (hx : 0 < (f x).re) (j : ℕ) :
    0 < (Q j x).re := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    have hi := integrable_compactlySupportedMulConvolution_integrand m f (Q j).continuous x
    rw [compactlySupportedMulConvolutionPowers, compactlySupportedMulConvolution_apply]
    refine lt_of_lt_of_eq ?_ (integral_re hi)
    change 0 < ∫ y, (f y * Q j (y⁻¹ * x)).re ∂m
    refine integral_pos_of_integrable_nonneg_nonzero (x := 1)
      (Complex.continuous_re.comp (f.continuous.mul ((Q j).continuous.comp
        (continuous_inv.mul continuous_const)))) hi.re ?_ ?_
    · intro y
      simp only [Pi.zero_apply, Complex.mul_re, (hf y).2, zero_mul, sub_zero]
      exact mul_nonneg (hf y).1 (powers_nonneg m hf j _).1
    · simp only [inv_one, one_mul, Complex.mul_re, (hf 1).2, zero_mul, sub_zero]
      exact (mul_pos h1 ih).ne'
end Powers

namespace ComplexPlace
open KTheory NumberField
variable {K : Type} [Field K] [NumberField K] {v : InfinitePlace K} (hv : v.IsComplex)
  {r : ℕ} (n : ℕ) [NeZero n]
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "F" => placeCompletion K w
local notation "L" => Langlands.GeneralLinear r F
local notation "G" => Langlands.GeneralLinear r ℂ
local notation "e" => linearModel hv r

private instance : SecondCountableTopology G :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

/-- A sufficient strict lower bound on the radius for detection at `x` by all powers. -/
def detectionBound (x : L) : ℝ :=
  max (radialHeight n (e 1).val) (radialHeight n (e x).val)

omit [NeZero n] in
theorem exists_detection_radius {D : Set L} (hD : IsCompact D) :
    ∃ R : ℝ, ∀ x ∈ D, detectionBound hv n x < R := by
  have hc : Continuous (fun y : L => radialHeight n (e y).val) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact ((contDiffAt_radialHeight n (e x).isUnit).continuousAt.comp
      Units.continuous_val.continuousAt).comp (e).continuous.continuousAt
  obtain ⟨b,hb⟩ := (hD.image (continuous_const.max hc : Continuous (detectionBound hv n))).bddAbove
  exact ⟨b+1, fun x hx => (hb ⟨x,hx,rfl⟩).trans_lt (lt_add_one b)⟩

variable [MeasurableSpace (Langlands.GeneralLinear r ℂ)] [BorelSpace (Langlands.GeneralLinear r ℂ)]
  (μ : Measure (Langlands.GeneralLinear r ℂ)) [IsHaarMeasure μ]

theorem linearPower_nonneg (R : ℝ) (j : ℕ) (x : L) :
    0 ≤ (linearPower hv μ n R j x).re ∧ (linearPower hv μ n R j x).im = 0 :=
  powers_nonneg μ (f := radialSource r (NeZero.pos n) R)
    (fun g => weightedRadialCutoff_nonneg (NeZero.pos n) R g.isUnit) j (e x)

theorem linearPower_pos {R : ℝ} {x : L} (hR : detectionBound hv n x < R) (j : ℕ) :
    0 < (linearPower hv μ n R j x).re := by
  obtain ⟨h1,hx⟩ := max_lt_iff.mp hR
  rw [map_one] at h1
  exact powers_pos μ (f := radialSource r (NeZero.pos n) R)
    (fun g => weightedRadialCutoff_nonneg (NeZero.pos n) R g.isUnit)
    (weightedRadialCutoff_pos (NeZero.pos n) (1 : G).isUnit h1)
    (x := e x) (weightedRadialCutoff_pos (NeZero.pos n) (e x).isUnit hx) j

theorem linearPower_orbital_pos {x : L} (hx : IsRegularSemisimple x)
    (ν : Measure (LeftQuotient (glCentralizer x))) [IsFiniteMeasureOnCompacts ν]
    [IsOpenPosMeasure ν] {R : ℝ} (hR : detectionBound hv n x < R) (j : ℕ) :
    0 < (orbitalIntegral x ν (linearPower hv μ n R j)).re := by
  let : T2Space F := inferInstanceAs (T2Space v.Completion)
  let : LocallyCompactSpace L := (e).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let : SecondCountableTopology L := (e).toHomeomorph.secondCountableTopology
  let f := linearPower hv μ n R j
  let g := compactlySupportedMulConvolutionPowers μ (radialSource r (NeZero.pos n) R) j
  have hf : Continuous f := g.continuous.comp (e).continuous
  have hs : HasCompactSupport f := g.hasCompactSupport.comp_homeomorph (e).toHomeomorph
  let t := twistedOrbitFunction (MonoidHom.id L) x f
  have ht : Continuous t := by
    apply continuous_quot_lift
    exact hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have hi : Integrable t ν := ht.integrable_of_hasCompactSupport
    (hasCompactSupport_regularSemisimpleOrbitFunction x hx hs)
  refine lt_of_lt_of_eq ?_ (integral_re hi)
  change 0 < ∫ q, (t q).re ∂ν
  refine integral_pos_of_integrable_nonneg_nonzero (x := leftQuotientMap (glCentralizer x) 1)
    (Complex.continuous_re.comp ht) hi.re ?_ ?_
  · intro q
    induction q using Quotient.inductionOn with
    | h y => exact (linearPower_nonneg hv n μ R j (y⁻¹ * x * y)).1
  · change (f ((1 : L)⁻¹ * x * 1)).re ≠ 0
    rw [inv_one, one_mul, mul_one]
    exact (linearPower_pos hv n μ hR j).ne'

end ComplexPlace
end Langlands.KazhdanPatterson.KPArchRadial
