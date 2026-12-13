import Langlands.Representation.RealReductive.CompactCartanTestEstimateReductionStatement
import Langlands.Representation.RealReductive.EllipticTestMajorant
import Langlands.Representation.RealReductive.EllipticLength

/-! # The translated order-zero estimate for elliptic Cartan test integrals -/

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup Filter Set
open scoped NNReal ENNReal _root_.Topology

open private continuous_cartanZeroExpToSubgroup cartanZeroExpToSubgroup_add from
  Langlands.Representation.RealReductive.CartanSubgroupExponential

universe u v

private theorem integral_of_majorant {E : Type*} [MeasurableSpace E] {m : Measure E}
    {K U : Set E} (hK : MeasurableSet K) (hKU : K ⊆ U) {F : E → ℝ≥0∞}
    {A B : ℝ≥0∞} (hA : A < ∞) (hB : B < ∞) (hF : (∫⁻ y in U, F y ∂m) ≤ B)
    {f : E → ℝ} (hf : ∀ y, 0 ≤ f y) (hle : ∀ y ∈ K, ENNReal.ofReal (f y) ≤ A * F y) :
    (∫ y in K, f y ∂m) ≤ A.toReal * B.toReal := by
  have h : ‖∫ y in K, f y ∂m‖ₑ ≤ A * B := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine (setLIntegral_mono' hK (g := fun y => A * F y) (fun y hy => ?_)).trans ?_
    · rw [← ofReal_norm, Real.norm_of_nonneg (hf y)]
      exact hle y hy
    rw [lintegral_const_mul' _ _ hA.ne]
    exact mul_le_mul_right ((lintegral_mono_set hKU).trans hF) _
  rw [← ENNReal.toReal_mul]
  exact (le_abs_self _).trans (by
    simpa only [toReal_enorm, Real.norm_eq_abs] using ENNReal.toReal_mono (ENNReal.mul_lt_top hA hB).ne h)

set_option maxHeartbeats 850000 in
/-- The order-zero estimate in translated exponential coordinates, uniformly
in the centre, compact set and test. -/
theorem compactCartanTestL1 : CompactCartanTestL1Statement.{u,v} := by
  intro A _ _ _ _ _ G _ _ _ R hR h hh P hP d μ _ μH _ _ ν hν
  let := borel (R.cartanZeroLieAlgebra h)
  let : BorelSpace (R.cartanZeroLieAlgebra h) := ⟨rfl⟩
  intro m _
  let := R.t2Space
  let := R.secondCountableTopology
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let := R.compactSpace_cartanSubgroup_of_isEllipticCartan (connectedRealPointsInnerType A G R hR) hh
  obtain ⟨C,hC,p,hl⟩ := R.exists_elliptic_length_le hR hh
  obtain ⟨r,hr⟩ := R.exists_ellipticXiKernel_lt_top hR hh d μ μH
  let F (t : R.cartanSubgroup h) := ∫⁻ g, R.ellipticXiKernel d r t g ∂μ
  have hm : Measurable F := (R.continuous_ellipticXiKernel (h := h) d r).measurable.lintegral_prod_right
  obtain ⟨U,hU,B,hB,hchart⟩ := exists_translated_exp_bound m μH
    (R.cartanZeroExpToSubgroup hR hh.1.1) (continuous_cartanZeroExpToSubgroup R hR hh.1.1)
    (isOpenMap_cartanZeroExpToSubgroup hR hh.1.1) (cartanZeroExpToSubgroup_add R hR hh.1.1) F hm hr
  let q := P.card + 2 * P.card * p * r
  let s : {r : ℝ // 0 ≤ r} := ⟨r,Nat.cast_nonneg _⟩
  let L := (μH univ)⁻¹
  have hL : L < ∞ := ENNReal.inv_lt_top.mpr (isOpen_univ.measure_pos μH univ_nonempty)
  refine ⟨U,hU,⟨L.toReal * C ^ r * B.toReal, by positivity⟩,q,s,?_⟩
  intro f _ x ε hε _ K hK hKU hgap
  let S := schwartzSeminormFamily d ([], [], s) f
  have hS : 0 ≤ S := apply_nonneg _ _
  let T := L * ENNReal.ofReal (C ^ r * S)
  have hT : T < ∞ := ENNReal.mul_lt_top hL ENNReal.ofReal_lt_top
  rw [← integral_const_mul]
  refine (integral_of_majorant hK.measurableSet hKU hT hB (hchart x.val.1)
    (fun Y => mul_nonneg (pow_nonneg hε.le _) (norm_nonneg _)) ?_).trans_eq ?_
  · intro Y hY
    exact elliptic_test_majorant hR hh hP d μ μH ν hν hC hl r f
      (x * R.rhoCoverExp hR hh.1 hP Y) hε (hgap Y hY)
  · change T.toReal * B.toReal = L.toReal * C ^ r * B.toReal * S
    rw [show T = L * ENNReal.ofReal (C ^ r * S) from rfl, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    ring

end Langlands.RealReductive
