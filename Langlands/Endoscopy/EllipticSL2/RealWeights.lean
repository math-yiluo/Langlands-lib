import Langlands.Endoscopy.EllipticSL2.RealCircle
import Langlands.Endoscopy.EllipticSL2.CharacterCoefficients
import Langlands.HarmonicAnalysis.TorusFourierInversion

/-! # Integer weights and character integrals of the real norm-one torus -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis.TorusFourier

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact
attribute [local instance high] torusTopology

variable (d : ℝ) [Fact (¬ IsSquare d)]

/-- The character of weight `n ()` in the chosen complex coordinates. -/
def realWeight (n : Unit → ℤ) : Torus d →ₜ* ℂˣ where
  toFun z := Circle.toUnits (realTorusCircle d z () ^ n ())
  map_one' := by simp
  map_mul' z w := by simp only [map_mul, Pi.mul_apply, mul_zpow]
  continuous_toFun := by
    rw [Units.continuous_iff]
    have hc := ((continuous_apply ()).comp (realTorusCircle d).continuous).zpow (n ())
    exact ⟨continuous_subtype_val.comp hc, continuous_subtype_val.comp hc.inv⟩

theorem realWeight_apply (n : Unit → ℤ) (z : Torus d) :
    (realWeight d n z : ℂ) = torusCharacter n (realTorusCircle d z) := by
  change ((realTorusCircle d z () ^ n () : Circle) : ℂ) = _
  simp [torusCharacter]

theorem realWeight_neg (n : Unit → ℤ) : realWeight d (-n) = (realWeight d n)⁻¹ := by
  refine DFunLike.ext _ _ fun z => ?_
  change Circle.toUnits (_ ^ (-n ())) = (Circle.toUnits (_ ^ n ()))⁻¹
  rw [zpow_neg, map_inv]

variable {d}

theorem torusFourierCoeff_realTorusCircle [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
    (dt : Measure (Torus d)) (g : Torus d → ℂ) (n : Unit → ℤ) :
    torusFourierCoeff (dt.map (realTorusCircle d)) (g ∘ (realTorusCircle d).symm) n =
      characterIntegral dt g (realWeight d n) := by
  have hp : MeasurePreserving (realTorusCircle d) dt (dt.map (realTorusCircle d)) :=
    ⟨(realTorusCircle d).continuous.measurable, rfl⟩
  rw [torusFourierCoeff, ← hp.integral_comp
    (realTorusCircle d).toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  simp [characterIntegral, realWeight_apply]

variable (d)

theorem realWeight_injective : Function.Injective (realWeight d) := by
  intro n m h
  have he (z : Unit → Circle) : torusCharacter n z = torusCharacter m z := by
    obtain ⟨x, rfl⟩ := (realTorusCircle d).surjective z
    rw [← realWeight_apply, ← realWeight_apply, h]
  have h1 (z : Unit → Circle) : torusCharacter (n - m) z = 1 := by
    rw [sub_eq_add_neg, torusCharacter_add, he, ← torusCharacter_add, add_neg_cancel,
      torusCharacter_zero]
  let μ : Measure (Unit → Circle) := Measure.haar
  have hv : (μ.real Set.univ : ℂ) ≠ 0 := by
    exact_mod_cast (measureReal_univ_pos (μ := μ)).ne'
  by_contra hne
  have hi := integral_torusCharacter μ (n - m)
  simp [h1, sub_ne_zero.mpr hne, hv] at hi

theorem realWeight_surjective : Function.Surjective (realWeight d) := by
  classical
  intro θ
  let _ := borel (Torus d)
  let _ : BorelSpace (Torus d) := ⟨rfl⟩
  let dt : Measure (Torus d) := Measure.haar
  let g : Torus d → ℂ := fun z => (θ⁻¹ z : ℂ)
  have hg : Continuous g := Units.continuous_val.comp θ⁻¹.continuous
  let _ : (dt.map (realTorusCircle d)).IsHaarMeasure := (realTorusCircle d).isHaarMeasure_map dt
  by_contra h
  have hz (n : Unit → ℤ) :
      torusFourierCoeff (dt.map (realTorusCircle d)) (g ∘ (realTorusCircle d).symm) n = 0 := by
    rw [torusFourierCoeff_realTorusCircle]
    have hn : θ ≠ realWeight d n := fun hn => h ⟨n, hn.symm⟩
    simpa [characterIntegral, inv_mul_eq_one, hn, g] using
      characterIntegral_one dt (θ⁻¹ * realWeight d n)
  have hf := eq_zero_of_torusFourierCoeff_eq_zero (dt.map (realTorusCircle d))
    (hg.comp (realTorusCircle d).symm.continuous) hz
  exact (θ⁻¹ ((realTorusCircle d).symm 1)).ne_zero (congrFun hf 1)

end Langlands.Endoscopy.EllipticSL2
