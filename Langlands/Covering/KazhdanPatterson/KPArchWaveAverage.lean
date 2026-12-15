import Langlands.Covering.KazhdanPatterson.KPArchWave
import Langlands.Covering.KazhdanPatterson.KPArchPlaceFactors

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator Manifold ContDiff Real

namespace Langlands.KazhdanPatterson.KPArchRadial

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Global

variable {K : Type*} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
local notation "L" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ
local notation "G" => InfiniteAdelicGL K 2
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
local notation "B" => kpHeightSection (compact P) (H P)

private local instance msK : MeasurableSpace (unitaryCompact 𝕜 2) := borel _
private local instance bsK : BorelSpace (unitaryCompact 𝕜 2) := ⟨rfl⟩

private def compactLaw : Measure (unitaryCompact 𝕜 2) :=
  match P with
  | .ofIsReal _ => RealPrincipalSeriesDuality.haarK 2
  | .ofIsComplex _ => ComplexDuality.unitaryHaar 2

omit [NumberField K] in
private theorem invariant_compactLaw (s : ℝ) (g h : L) :
    (∫ k, wavePair P.place.mult s h (k.val * g) ∂compactLaw P) =
      ∫ k, wavePair P.place.mult s h k.val ∂compactLaw P := by
  cases P with
  | ofIsReal hw =>
    simp only [ArchimedeanPlaceModel.place, hw.mult_eq_one, Nat.cast_one]
    exact KIntegralInvariance.integral_mul_eq (smooth_wavePair _ _ _) (wavePair_real s h) g
  | ofIsComplex hw =>
    simp only [ArchimedeanPlaceModel.place, hw.mult_eq_two, Nat.cast_ofNat]
    exact ComplexKIntegralInvariance.integral_mul_eq (wavePair_complex s h) g

private def asMatrix (k : unitaryCompact 𝕜 2) : U := ⟨k.val.val, k.property⟩

private theorem continuous_asMatrix : Continuous (asMatrix (𝕜 := 𝕜)) :=
  (Units.continuous_val.comp continuous_subtype_val).subtype_mk _

private theorem asMatrix_val (k : unitaryCompact 𝕜 2) : Unitary.toUnits (asMatrix k) = k.val :=
  Units.ext rfl

variable [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]

/-- The probability measure on unitary matrices induced by normalized compact Haar. -/
def unitaryLaw : Measure U := (compactLaw P).map asMatrix

omit [NumberField K] in
instance : IsProbabilityMeasure (unitaryLaw P) := by
  have h : IsProbabilityMeasure (compactLaw P) := by
    cases P with
    | ofIsReal _ => exact inferInstanceAs (IsProbabilityMeasure (RealPrincipalSeriesDuality.haarK 2))
    | ofIsComplex _ => exact inferInstanceAs (IsProbabilityMeasure (ComplexDuality.unitaryHaar 2))
  constructor
  rw [unitaryLaw, Measure.map_apply continuous_asMatrix.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

omit [NumberField K] in
private theorem invariant_unitaryLaw (s : ℝ) (g h : L) :
    (∫ k, wavePair P.place.mult s h (Unitary.toUnits k * g) ∂unitaryLaw P) =
      ∫ k, wavePair P.place.mult s h (Unitary.toUnits k) ∂unitaryLaw P := by
  have ht : Continuous (Unitary.toUnits : U → L) :=
    Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩
  have hf := (smooth_wavePair (P.place.mult : ℝ) s h).continuous
  rw [unitaryLaw, integral_map continuous_asMatrix.measurable.aemeasurable
      (show Continuous (fun k : U => wavePair P.place.mult s h (Unitary.toUnits k * g)) from
        hf.comp (ht.mul continuous_const)).aestronglyMeasurable,
    integral_map continuous_asMatrix.measurable.aemeasurable (show Continuous (fun k : U => wavePair P.place.mult s h (Unitary.toUnits k)) from
      hf.comp ht).aestronglyMeasurable]
  simp only [asMatrix_val]
  exact invariant_compactLaw P s g h

omit [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
  [NumberField K] in
theorem section_eq_wave (k : U) (s : ℝ) (g : G) : B (k, s) g =
    wave P.place.mult s (Unitary.toUnits k * readPlace P (archimedeanGLCoordinates K 2 g)) := by
  simp only [kpHeightSection, H, compact, map_mul, ContinuousMulEquiv.apply_symm_apply,
    readPlace_inclusion, wave, Real.inner_apply, Complex.ofReal_exp, ← Complex.exp_add,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  congr 1
  ring

/-- The spherical coefficient at a given real frequency. -/
def spherical (s : ℝ) (g : G) : ℂ := ∫ k, B (k, s) g ∂unitaryLaw P

omit [NumberField K] in
theorem spherical_pair (s : ℝ) (g h : G) :
    (∫ k, conj (B (k, s) g) * B (k, s) (g * h) ∂unitaryLaw P) = spherical P s h := by
  let j := fun x => readPlace P (archimedeanGLCoordinates K 2 x)
  have h0 (k : U) : wave (P.place.mult : ℝ) s (Unitary.toUnits k) = 1 := by
    simp [wave, height_unitary]
  simpa only [spherical, section_eq_wave, wavePair, h0, map_one, one_mul, j, map_mul, mul_assoc]
    using invariant_unitaryLaw P s (j g) (j h)

end Langlands.KazhdanPatterson.KPArchRadial
