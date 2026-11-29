import Langlands.Representation.Archimedean.RealLeviTorus
import Langlands.Representation.Archimedean.RealJacquetMatrixCoefficient

/-! # A spherical majorant for real standard matrix coefficients -/

noncomputable section

open MeasureTheory Matrix Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open scoped Matrix.Norms.Operator

namespace Langlands.Archimedean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open RealInducedStandardBound RealLeviTorus RealPrincipalSeriesDuality RealJacquetCoefficient
  RealInducedTorusCore RealInducedBlockBound PartialJacquet

attribute [local instance] measurableSpaceK
local instance borelSpaceK_spherical (n : ℕ) : BorelSpace (unitaryCompact ℝ n) := ⟨rfl⟩
attribute [local instance] RealBlockLimit.secondCountableTopology_unitaryCompact

variable {n : ℕ}

private theorem torus_mass_pos (r : ℕ) : 0 < (torusMeasure r).real Set.univ := by
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  constructor
  · rw [torusMeasure, Measure.pi_univ]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => ?_)
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc,
      sub_zero, ENNReal.ofReal_ne_zero_iff]
    positivity
  · exact measure_lt_top _ _

private theorem integrable_average_left {E : Type*} [NormedAddCommGroup E]
    {F : Langlands.GeneralLinear n ℝ → E} (hF : Continuous F) (L : List (Slot n)) :
    Integrable (fun p : unitaryCompact ℝ n × (Fin L.length → ℝ) =>
      F (torusElem L p.2 * p.1.1)) ((haarK n).prod (torusMeasure L.length)) := by
  have hcompact : IsCompact (Set.univ : Set (unitaryCompact ℝ n)) := isCompact_univ
  obtain ⟨C, hC⟩ := (hcompact.image (hF.comp continuous_subtype_val)).isBounded.exists_norm_le
  refine Integrable.of_bound ?_ C (Filter.Eventually.of_forall fun p => ?_)
  · exact (hF.comp (((continuous_torusElem L).comp continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst))).aestronglyMeasurable
  · exact hC _ ⟨⟨_, mul_mem (torusElem_mem_unitaryCompact L p.2) p.1.2⟩, Set.mem_univ _, rfl⟩

/-- Integrating a compact left translate over the rotation parameters and the full
compact group multiplies its Haar integral by the mass of the rotation parameters. -/
private theorem integral_average_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : Langlands.GeneralLinear n ℝ → E} (hF : Continuous F)
    (L : List (Slot n)) :
    ∫ k : unitaryCompact ℝ n, (∫ θ, F (torusElem L θ * k.1) ∂torusMeasure L.length) ∂haarK n =
      (torusMeasure L.length).real Set.univ • ∫ k : unitaryCompact ℝ n, F k.1 ∂haarK n := by
  rw [integral_integral_swap (integrable_average_left hF L)]
  have hleft : ∀ θ, (∫ k : unitaryCompact ℝ n, F (torusElem L θ * k.1) ∂haarK n) =
      ∫ k : unitaryCompact ℝ n, F k.1 ∂haarK n := fun θ =>
    integral_mul_left_eq_self (μ := haarK n) (fun k : unitaryCompact ℝ n => F k.1)
      ⟨torusElem L θ, torusElem_mem_unitaryCompact L θ⟩
  simp only [hleft, integral_const]

/-- The norm of an inverse-series matrix coefficient of a real standard is bounded
by a constant times the compact integral of the corresponding spherical majorant. -/
def RealStandardSphericalCoefficientStatement : Prop :=
  ∀ (n : ℕ) (ds : List RealBlock), realRank ds = n →
    ∀ (u h : Langlands.GeneralLinear n ℝ → ℂ),
      u ∈ kFiniteFunctions (principalSeries ℝ n (dualChar (realPositionCharacter ds)))
        (unitaryCompact ℝ n) →
      h ∈ kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Langlands.GeneralLinear n ℝ,
        ‖mc u h g‖ ≤ C * ∫ κ : unitaryCompact ℝ n,
          ‖expFun n (fun l => -realPositionBlockExponent ds l) (κ.1 * g)‖ ∂haarK n

theorem realStandardSphericalCoefficient : RealStandardSphericalCoefficientStatement := by
  intro n ds hN u h hu hh
  obtain ⟨C₀, hC₀⟩ := exists_bound hN hu hh
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C, hC, fun g => ?_⟩
  let L := slots ds n
  let a := (torusMeasure L.length).real Set.univ
  have ha : 0 < a := torus_mass_pos L.length
  let F := fun k => u (k * g) * h k
  let E := expFun n (fun l => -realPositionBlockExponent ds l)
  let B := fun k => ‖E (k * g)‖
  have hF : Continuous F := (hu.1.1.continuous.comp (continuous_id.mul continuous_const)).mul
    (contMDiff_of_mem_realStandardModule hh.1).continuous
  have hE : Continuous E := (contMDiff_expFun n _).continuous
  have hB : Continuous B := (hE.comp (continuous_id.mul continuous_const)).norm
  have hpt (k : unitaryCompact ℝ n) :
      ‖∫ θ, F (torusElem L θ * k.1) ∂torusMeasure L.length‖ ≤
        C * ∫ θ, B (torusElem L θ * k.1) ∂torusMeasure L.length := by
    have hF' : Continuous (fun x => u (x * (k.1 * g)) * h (x * k.1)) := by
      convert hF.comp (continuous_id.mul (continuous_const (y := k.1))) using 1
      funext x
      change u (x * (k.1 * g)) * h (x * k.1) = u (x * k.1 * g) * h (x * k.1)
      rw [mul_assoc x k.1 g]
    have hG' : Continuous (fun x => E (x * (k.1 * g)) *
        expFun n (realPositionBlockExponent ds) (x * k.1)) :=
      (hE.comp (continuous_id.mul continuous_const)).mul
        ((contMDiff_expFun n _).continuous.comp (continuous_id.mul continuous_const))
    have ht := hC₀ (k.1 * g) k.1
    rw [coeffs_eq_integral hF', coeffs_eq_integral hG'] at ht
    simp only [mul_one, ← mul_assoc] at ht
    change ‖∫ θ, F (torusElem L θ * k.1) ∂torusMeasure L.length‖ ≤ C₀ *
      ‖∫ θ, E (torusElem L θ * k.1 * g) *
        expFun n (realPositionBlockExponent ds) (torusElem L θ * k.1) ∂torusMeasure L.length‖ at ht
    have heq (θ : Fin L.length → ℝ) :
        expFun n (realPositionBlockExponent ds) (torusElem L θ * k.1) = 1 := by
      have hk := mul_mem (torusElem_mem_unitaryCompact L θ) k.2
      rw [← one_mul (torusElem L θ * k.1), expFun_mul _ _ _ hk, expFun_one]
    simp only [heq, mul_one] at ht
    refine ht.trans ((mul_le_mul_of_nonneg_right (le_max_left C₀ (0 : ℝ)) (norm_nonneg _)).trans ?_)
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hC
  have hnorm := norm_integral_le_integral_norm
    (μ := haarK n) (fun k : unitaryCompact ℝ n => ∫ θ, F (torusElem L θ * k.1) ∂torusMeasure L.length)
  have hmono := integral_mono
    (integrable_average_left hF L).integral_prod_left.norm
    ((integrable_average_left hB L).integral_prod_left.const_mul C) hpt
  have htotal := hnorm.trans hmono
  rw [integral_average_left hF, norm_smul, Real.norm_of_nonneg ha.le,
    integral_const_mul, integral_average_left hB, smul_eq_mul] at htotal
  apply le_of_mul_le_mul_left (a := a) _ ha
  calc a * ‖mc u h g‖ ≤ C * (a * ∫ k : unitaryCompact ℝ n, B k.1 ∂haarK n) := htotal
    _ = a * (C * ∫ k : unitaryCompact ℝ n, B k.1 ∂haarK n) := by ring

end Langlands.Archimedean
