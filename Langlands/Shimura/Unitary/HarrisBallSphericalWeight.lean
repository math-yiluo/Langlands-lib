import Langlands.Shimura.Unitary.HarrisBallBoundaryAction
import Langlands.Shimura.Unitary.HarrisBallTrivialization
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Spherical averaging of the boundary cocycle -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {I : Type} [DecidableEq I] {d : I}

local notation "m" => r + 1
local notation "S" => HarrisBallBoundary m
local notation "G" => HarrisUnitaryGroup (r + 2) I d
local notation "K" => harrisUnitaryCompact (r + 2) I d
local notation "η" => harrisBoundarySphereMeasure m

/-- The polar measure on the sphere of isotropic directions, normalized to mass one. -/
def harrisBallBoundaryProbability (r : ℕ) : Measure (HarrisBallBoundary (r + 1)) :=
  (harrisBoundarySphereMeasure (r + 1) univ)⁻¹ • harrisBoundarySphereMeasure (r + 1)

local notation "σ" => harrisBallBoundaryProbability r

private theorem harrisBoundarySphereMass_ne_zero (r : ℕ) :
    harrisBoundarySphereMeasure (r + 1) univ ≠ 0 := by
  let E := EuclideanSpace ℂ (Fin (r + 1))
  let e : (Fin (r + 1) → ℂ) ≃L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ _).symm
  let μ : Measure E := Measure.map e volume
  let : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  change μ.toSphere univ ≠ 0
  exact fun h => μ.toSphere_ne_zero (measure_univ_eq_zero.mp h)

instance instIsProbabilityMeasureHarrisBallBoundary : IsProbabilityMeasure σ where
  measure_univ := ENNReal.inv_mul_cancel (harrisBoundarySphereMass_ne_zero r)
    (measure_lt_top η univ).ne

private local instance : CompactSpace S :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

/-- The inverse power of the absolute value of the boundary denominator. -/
def harrisBallBoundaryPower (s : ℝ) (g : G) (z : S) : ℝ :=
  ‖harrisBallBoundaryDenom g z‖ ^ (-s)

theorem harrisBallBoundaryPower_pos (s : ℝ) (g : G) (z : S) : 0 < harrisBallBoundaryPower s g z :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr (harrisBallBoundaryDenom_ne_zero g z)) _

theorem continuous_harrisBallBoundaryPower (s : ℝ) :
    Continuous (fun p : G × S => harrisBallBoundaryPower s p.1 p.2) := by
  have hnorm : Continuous (fun p : G × S => ‖harrisBallBoundaryDenom p.1 p.2‖) :=
    continuous_harrisBallBoundaryDenom.norm
  change Continuous (fun p : G × S => ‖harrisBallBoundaryDenom p.1 p.2‖ ^ (-s))
  exact hnorm.rpow_const (fun p => Or.inl (norm_ne_zero_iff.mpr
    (harrisBallBoundaryDenom_ne_zero p.1 p.2)))

private theorem continuous_harrisBallBoundaryPower_fixed (s : ℝ) (g : G) :
    Continuous (harrisBallBoundaryPower s g : S → ℝ) := by
  have hpair : Continuous (fun z : S => (g, z)) :=
    continuous_const.prodMk continuous_id
  exact Continuous.comp' (g := fun p : G × S => harrisBallBoundaryPower s p.1 p.2)
    (f := fun z : S => (g, z)) (continuous_harrisBallBoundaryPower s) hpair

theorem harrisBallBoundaryPower_mul (s : ℝ) (g h : G) (z : S) :
    harrisBallBoundaryPower s (g * h) z =
      harrisBallBoundaryPower s g (harrisBallBoundaryAct h z) * harrisBallBoundaryPower s h z := by
  simp only [harrisBallBoundaryPower, harrisBallBoundaryDenom_mul, norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

theorem harrisBallBoundaryPower_compact (s : ℝ) (k : K) (z : S) :
    harrisBallBoundaryPower s k.val z = 1 := by
  rw [harrisBallBoundaryPower, norm_harrisBallBoundaryDenom_compact, Real.one_rpow]

/-- The spherical weight obtained by averaging the inverse denominator power. -/
def harrisBallSphericalWeight (s : ℝ) (g : G) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ z, harrisBallBoundaryPower s g z ∂σ)

theorem harrisBallSphericalWeight_eq_lintegral (s : ℝ) (g : G) :
    harrisBallSphericalWeight s g = ∫⁻ z, ENNReal.ofReal (harrisBallBoundaryPower s g z) ∂σ := by
  have hInt : Integrable (harrisBallBoundaryPower s g) σ :=
    (continuous_harrisBallBoundaryPower_fixed s g).integrable_of_hasCompactSupport
      (μ := σ) (HasCompactSupport.of_compactSpace _)
  exact ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall fun z => (harrisBallBoundaryPower_pos s g z).le)

theorem harrisBallSphericalWeight_lt_top (s : ℝ) (g : G) : harrisBallSphericalWeight s g < ⊤ :=
  ENNReal.ofReal_lt_top

theorem harrisBallSphericalWeight_pos (s : ℝ) (g : G) : 0 < harrisBallSphericalWeight s g := by
  have hf : Measurable (fun z : S => ENNReal.ofReal (harrisBallBoundaryPower s g z)) :=
    (ENNReal.continuous_ofReal.comp (continuous_harrisBallBoundaryPower_fixed s g)).measurable
  rw [harrisBallSphericalWeight_eq_lintegral, lintegral_pos_iff_support hf]
  have hs : Function.support (fun z : S => ENNReal.ofReal (harrisBallBoundaryPower s g z)) = univ :=
    eq_univ_of_forall (fun z => (ENNReal.ofReal_pos.mpr (harrisBallBoundaryPower_pos s g z)).ne')
  rw [hs, measure_univ]
  exact zero_lt_one

open scoped Matrix.Norms.Operator in
theorem continuous_harrisBallSphericalWeight [Fintype I] (s : ℝ) :
    Continuous (harrisBallSphericalWeight (r := r) (I := I) (d := d) s) := by
  let : SecondCountableTopology G := Langlands.LinearLieGroup.secondCountableTopology_subgroup G
  let : LocallyCompactSpace G := (Langlands.LinearLieGroup.isExpLieAlgebra_of_isClosed G
    (isClosed_harrisUnitaryGroup (r + 2) I d)).locallyCompactSpace
  unfold harrisBallSphericalWeight
  refine ENNReal.continuous_ofReal.comp ?_
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (continuous_harrisBallBoundaryPower (d := d) s)
      (μ := σ) (s := (univ : Set S)) isCompact_univ

private theorem lintegral_harrisBallBoundaryAct_compact (k : K) {f : S → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, f (harrisBallBoundaryAct k.val z) ∂σ) = ∫⁻ z, f z ∂σ := by
  simp only [harrisBallBoundaryProbability, lintegral_smul_measure,
    (measurePreserving_harrisBallBoundaryAct_compact k).lintegral_comp hf]

theorem harrisBallSphericalWeight_compact_mul (s : ℝ) (k : K) (g : G) :
    harrisBallSphericalWeight s (k.val * g) = harrisBallSphericalWeight s g := by
  simp only [harrisBallSphericalWeight_eq_lintegral, harrisBallBoundaryPower_mul,
    harrisBallBoundaryPower_compact, one_mul]

theorem harrisBallSphericalWeight_mul_compact (s : ℝ) (g : G) (k : K) :
    harrisBallSphericalWeight s (g * k.val) = harrisBallSphericalWeight s g := by
  simp only [harrisBallSphericalWeight_eq_lintegral, harrisBallBoundaryPower_mul,
    harrisBallBoundaryPower_compact, mul_one]
  exact lintegral_harrisBallBoundaryAct_compact k ((ENNReal.continuous_ofReal.comp
    (continuous_harrisBallBoundaryPower_fixed s g)).measurable)

variable [MeasurableSpace (harrisUnitaryCompact (r + 2) I d)]
  [BorelSpace (harrisUnitaryCompact (r + 2) I d)]
  (ν : Measure (harrisUnitaryCompact (r + 2) I d))
  [IsProbabilityMeasure ν] [Measure.IsMulRightInvariant ν]

/-- Averaging from any starting direction against right invariant compact probability gives the
sphere integral. -/
theorem lintegral_harrisBallBoundaryOrbit (z : S) {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ k : K, f (harrisBallBoundaryAct k.val z) ∂ν) = ∫⁻ v, f v ∂σ := by
  have hconst (v : S) : (∫⁻ k : K, f (harrisBallBoundaryAct k.val v) ∂ν) =
      ∫⁻ k : K, f (harrisBallBoundaryAct k.val (harrisBallBoundaryBase r)) ∂ν := by
    obtain ⟨k, hk⟩ := exists_harrisBallBoundaryAct_compact (d := d) v
    simp_rw [← hk, ← harrisBallBoundaryAct_mul, ← Subgroup.coe_mul]
    let F (j : K) := f (harrisBallBoundaryAct j.val (harrisBallBoundaryBase r))
    have hF : Measurable F := hf.comp (continuous_harrisBallBoundaryAct.comp
      (continuous_subtype_val.prodMk continuous_const)).measurable
    calc
      _ = ∫⁻ j, F j ∂(Measure.map (fun j : K => j * k) ν) :=
        (lintegral_map hF (continuous_mul_const k).measurable).symm
      _ = _ := by rw [map_mul_right_eq_self]
  have hmeas : Measurable (fun p : S × K => f (harrisBallBoundaryAct p.2.val p.1)) :=
    hf.comp (continuous_harrisBallBoundaryAct.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).measurable
  calc
    _ = ∫⁻ v : S, ∫⁻ k : K, f (harrisBallBoundaryAct k.val v) ∂ν ∂σ := by
      simp only [hconst, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ k : K, ∫⁻ v : S, f (harrisBallBoundaryAct k.val v) ∂σ ∂ν :=
      lintegral_lintegral_swap hmeas.aemeasurable
    _ = _ := by
      simp only [lintegral_harrisBallBoundaryAct_compact _ hf, lintegral_const, measure_univ, mul_one]

set_option maxHeartbeats 1000000 in
/-- The product formula for the spherical weight. -/
theorem harrisBallSphericalWeight_product (s : ℝ) (x y : G) :
    (∫⁻ k : K, harrisBallSphericalWeight s (x * k.val * y) ∂ν) =
      harrisBallSphericalWeight s x * harrisBallSphericalWeight s y := by
  let F (g : G) (z : S) := ENNReal.ofReal (harrisBallBoundaryPower s g z)
  have hF (g : G) : Continuous (F g) :=
    Continuous.comp' (g := ENNReal.ofReal) (f := harrisBallBoundaryPower s g)
      ENNReal.continuous_ofReal (continuous_harrisBallBoundaryPower_fixed s g)
  have hkernel (k : K) (z : S) : F (x * k.val * y) z =
      F x (harrisBallBoundaryAct k.val (harrisBallBoundaryAct y z)) * F y z := by
    simp only [F, harrisBallBoundaryPower_mul, harrisBallBoundaryPower_compact, mul_one,
      ENNReal.ofReal_mul (harrisBallBoundaryPower_pos s x _).le]
  have hypair : Continuous (fun z : S => (y, z)) := continuous_const.prodMk continuous_id
  have hy : Continuous (harrisBallBoundaryAct y : S → S) :=
    Continuous.comp' (g := fun p : G × S => harrisBallBoundaryAct p.1 p.2)
      (f := fun z : S => (y, z)) continuous_harrisBallBoundaryAct hypair
  have hx_act : Continuous (fun p : G × S => F x (harrisBallBoundaryAct p.1 p.2)) :=
    Continuous.comp' (g := F x) (f := fun p : G × S => harrisBallBoundaryAct p.1 p.2)
      (hF x) continuous_harrisBallBoundaryAct
  have hpair : Continuous (fun p : K × S => (p.1.val, harrisBallBoundaryAct y p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (hy.comp continuous_snd)
  have hxy : Measurable (fun p : K × S => F x (harrisBallBoundaryAct p.1.val
      (harrisBallBoundaryAct y p.2))) :=
    (hx_act.comp hpair).measurable
  calc
    _ = ∫⁻ k : K, ∫⁻ z : S, F (x * k.val * y) z ∂σ ∂ν := by
      simp only [harrisBallSphericalWeight_eq_lintegral, F]
    _ = ∫⁻ k : K, ∫⁻ z : S,
        F x (harrisBallBoundaryAct k.val (harrisBallBoundaryAct y z)) * F y z ∂σ ∂ν := by
      simp only [hkernel]
    _ = ∫⁻ z : S, ∫⁻ k : K,
        F x (harrisBallBoundaryAct k.val (harrisBallBoundaryAct y z)) * F y z ∂ν ∂σ :=
      lintegral_lintegral_swap (hxy.mul ((hF y).measurable.comp measurable_snd)).aemeasurable
    _ = ∫⁻ z : S, harrisBallSphericalWeight s x * F y z ∂σ := by
      refine lintegral_congr fun z => ?_
      have hpair_z : Continuous (fun k : K => (k.val, harrisBallBoundaryAct y z)) :=
        continuous_subtype_val.prodMk continuous_const
      have hmeas : Measurable (fun k : K =>
          F x (harrisBallBoundaryAct k.val (harrisBallBoundaryAct y z))) :=
        (hx_act.comp hpair_z).measurable
      rw [lintegral_mul_const _ hmeas,
        lintegral_harrisBallBoundaryOrbit ν _ (hF x).measurable,
        harrisBallSphericalWeight_eq_lintegral s x]
    _ = _ := by
      rw [lintegral_const_mul _ (hF y).measurable, harrisBallSphericalWeight_eq_lintegral s y]

end Langlands.Shimura
