import Langlands.Endoscopy.EllipticSL2.RealWeights
import Langlands.Endoscopy.EllipticSL2.CharacterSeparation
import Langlands.HarmonicAnalysis.TorusFourierSynthesis
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Rapid character coefficients on the real elliptic torus -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis.TorusFourier
open scoped ComplexConjugate

namespace Langlands.Endoscopy.EllipticSL2

open RealSheets

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact
attribute [local instance high] torusTopology

variable {d : ℝ} [Fact (¬ IsSquare d)]

/-- All absolute moments of the coefficients in integer weights are finite. -/
def RapidRealCoefficients (c : (Torus d →ₜ* ℂˣ) → ℂ) : Prop :=
  ∀ k : ℕ, Summable (fun n : Unit → ℤ => ‖n‖ ^ k * ‖c (realWeight d n)‖)

variable [MeasurableSpace (Torus d)] (dt : Measure (Torus d))
  (c : (Torus d →ₜ* ℂˣ) → ℂ)

/-- The series for the convention in which the character integral pairs with the
character itself. The inverse transform uses the conjugate character. -/
def realCharacterSeries (z : Torus d) : ℂ :=
  ∑' n, c (realWeight d n) / (dt.real Set.univ : ℂ) * conj (torusCharacter n (realTorusCircle d z))

theorem realCharacterSeries_inv (he : ∀ θ, c θ⁻¹ = c θ) (z : Torus d) :
    realCharacterSeries dt c z⁻¹ = realCharacterSeries dt c z := by
  unfold realCharacterSeries
  rw [← (Equiv.neg (Unit → ℤ)).tsum_eq (fun n => c (realWeight d n) / (dt.real Set.univ : ℂ) *
    conj (torusCharacter n (realTorusCircle d z)))]
  simp only [Equiv.neg_apply, realWeight_neg, he, map_inv, torusCharacter_inv, torusCharacter_neg]

private theorem realSeries_moments (hc : RapidRealCoefficients c) :
    HasTorusMoments Measure.count (fun n : Unit → ℤ => -n)
      (fun n => c (realWeight d n) / (dt.real Set.univ : ℂ)) := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, fun k => integrable_count_iff.mpr ?_⟩
  simpa [norm_div, mul_div_assoc] using (hc k).div_const ‖(dt.real Set.univ : ℂ)‖

private theorem realCharacterSeries_comp :
    realCharacterSeries dt c ∘ (realTorusCircle d).symm = fun z =>
      ∑' n, c (realWeight d n) / (dt.real Set.univ : ℂ) * conj (torusCharacter n z) := by
  funext z
  simp [realCharacterSeries]

theorem realCharacterSeries_mem_torusTests (hc : RapidRealCoefficients c) :
    realCharacterSeries dt c ∈ torusTests d := by
  rw [mem_torusTests_iff_smooth_circle, realCharacterSeries_comp]
  have hn : Measurable (fun n : Unit → ℤ => -n) := measurable_of_countable _
  have hm := realSeries_moments dt c hc
  have h := isSmoothFiniteTorusFunction_torusSynthesis hn hm
  convert h using 1
  funext z
  rw [torusSynthesis, integral_countable (hm.integrable_mul_torusCharacter hn z)]
  simp [measureReal_def, torusCharacter_neg]

variable [BorelSpace (Torus d)] [dt.IsHaarMeasure]

theorem characterIntegral_realCharacterSeries (hc : RapidRealCoefficients c) :
    characterIntegral dt (realCharacterSeries dt c) = c := by
  funext θ
  obtain ⟨n, rfl⟩ := realWeight_surjective d θ
  let μ := dt.map (realTorusCircle d)
  let _ : μ.IsHaarMeasure := (realTorusCircle d).isHaarMeasure_map dt
  have hv : (μ.real Set.univ : ℂ) = dt.real Set.univ := by
    unfold μ
    have hmeas : Measurable (realTorusCircle d) := (realTorusCircle d).continuous.measurable
    rw [measureReal_def, Measure.map_apply hmeas MeasurableSet.univ,
      Set.preimage_univ, measureReal_def]
  have h0 : (dt.real Set.univ : ℂ) ≠ 0 := by
    exact_mod_cast (measureReal_univ_pos (μ := dt)).ne'
  have hs := integrable_count_iff.mp (realSeries_moments dt c hc).integrable
  rw [← torusFourierCoeff_realTorusCircle, realCharacterSeries_comp,
    torusFourierCoeff_tsum μ hs, hv, mul_div_cancel₀ _ h0]

theorem rapidRealCoefficients_characterIntegral (g : torusTests d) :
    RapidRealCoefficients (characterIntegral dt g.val) := by
  intro k
  let μ := dt.map (realTorusCircle d)
  let _ : μ.IsHaarMeasure := (realTorusCircle d).isHaarMeasure_map dt
  have hg := (mem_torusTests_iff_smooth_circle d _).mp g.property
  have hs := summable_norm_torusFourierCoeff μ
    (isSmoothFiniteTorusFunction_iterate_torusPartialDeriv hg () k)
  refine hs.congr fun n => ?_
  have hn : ‖n‖ = ‖n ()‖ := by
    have he : (fun _ : Unit => n ()) = n := by funext u; cases u; rfl
    simpa only [he] using pi_norm_const (ι := Unit) (n ())
  rw [torusFourierCoeff_iterate_torusPartialDeriv μ hg, torusFourierCoeff_realTorusCircle,
    norm_mul, norm_pow, hn]
  simp [Complex.norm_intCast, Int.norm_eq_abs]

theorem realCharacterSeries_characterIntegral {g : Torus d → ℂ} (hg : Continuous g)
    (h : RapidRealCoefficients (characterIntegral dt g)) :
    realCharacterSeries dt (characterIntegral dt g) = g := by
  have hm := realCharacterSeries_mem_torusTests dt _ h
  exact eq_of_characterIntegral_eq dt (charactersSeparate_realTorus d)
    (test_continuous (coords_continuous d) ⟨_,hm⟩) hg (characterIntegral_realCharacterSeries dt _ h)

theorem mem_torusTests_iff_rapidRealCoefficients {g : Torus d → ℂ} (hg : Continuous g) :
    g ∈ torusTests d ↔ RapidRealCoefficients (characterIntegral dt g) := by
  refine ⟨fun h => rapidRealCoefficients_characterIntegral dt ⟨g,h⟩, fun h => ?_⟩
  rw [← realCharacterSeries_characterIntegral dt hg h]
  exact realCharacterSeries_mem_torusTests dt _ h

end Langlands.Endoscopy.EllipticSL2
