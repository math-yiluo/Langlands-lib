import Langlands.Representation.Archimedean.RankOneWallMatching
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # The integrable density from two normalized wall formulas -/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ContDiff Distributions Topology
open Langlands.Analysis Langlands.HarmonicAnalysis

namespace Langlands.Archimedean

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {U : Opens Z} {V : Opens ℝ}

/-- The density of the two regularized formulas in the invariant quadratic
coordinate. It is assigned value zero on the wall. -/
def rankOneWallDensity (P N : Z × ℝ → ℂ) (x : Z × ℝ) : ℂ :=
  (Real.sqrt |x.2|)⁻¹ • (if 0 < x.2 then P else N) (x.1, Real.sqrt |x.2|)

omit [FiniteDimensional ℝ Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z] in
@[simp] theorem rankOneWallDensity_zero (P N : Z × ℝ → ℂ) (z : Z) :
    rankOneWallDensity P N (z,0) = 0 := by simp [rankOneWallDensity]

omit [FiniteDimensional ℝ Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z] in
theorem rankOneWallDensity_pos (P N : Z × ℝ → ℂ) (z : Z) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) * rankOneWallDensity P N (z,t^2) = P (z,t) := by
  simp only [rankOneWallDensity, ite_eq_left (sq_pos_of_pos ht), abs_of_nonneg (sq_nonneg t),
    Real.sqrt_sq ht.le, Complex.real_smul, Complex.ofReal_inv]
  rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr ht.ne')]

omit [FiniteDimensional ℝ Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z] in
theorem rankOneWallDensity_neg (P N : Z × ℝ → ℂ) (z : Z) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) * rankOneWallDensity P N (z,-(t^2)) = N (z,t) := by
  simp only [rankOneWallDensity, ite_eq_right (not_lt.mpr (neg_nonpos.mpr (sq_nonneg t))),
    abs_neg, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.le, Complex.real_smul, Complex.ofReal_inv]
  rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr ht.ne')]

variable [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [IsLocallyFiniteMeasure μ]

private theorem weight_locallyIntegrable :
    LocallyIntegrable (fun x : Z × ℝ => (Real.sqrt |x.2|)⁻¹) (μ.prod volume) := by
  have hw : LocallyIntegrable (fun q : ℝ => (Real.sqrt |q|)⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (μ := volume) (C := 1) (α := 1/2)
      (by simp) (by simp; norm_num) (Eventually.of_forall fun q => ?_) (by fun_prop)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      Real.sqrt_eq_rpow, ← Real.rpow_neg (abs_nonneg _), Real.norm_eq_abs, one_mul]
  intro x
  obtain ⟨s, hs, hi⟩ := hw x.2
  obtain ⟨K, hK, -, hc⟩ := local_compact_nhds (univ_mem : univ ∈ 𝓝 x.1)
  have hfin : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
  refine ⟨K ×ˢ s, prod_mem_nhds hK hs, ?_⟩
  rw [IntegrableOn, ← Measure.prod_restrict]
  exact hi.comp_snd (μ.restrict K)

/-- Local integrability across the wall follows from the inverse square-root
weight and continuity of the two regularized formulas. -/
theorem locallyIntegrable_rankOneWallDensity {P N : Z × ℝ → ℂ}
    (hp : Continuous P) (hn : Continuous N) :
    LocallyIntegrable (rankOneWallDensity P N) (μ.prod volume) := by
  let E := {x : Z × ℝ | 0 < x.2}
  have hm : MeasurableSet E := (isOpen_lt continuous_const continuous_snd).measurableSet
  let a := fun x : Z × ℝ => (x.1, Real.sqrt |x.2|)
  have ha : Continuous a := continuous_fst.prodMk continuous_snd.abs.sqrt
  have hw := weight_locallyIntegrable μ
  have h1 := (hw.smul_continuous (hp.comp ha)).indicator hm
  have h2 := (hw.smul_continuous (hn.comp ha)).indicator hm.compl
  convert h1.add h2 using 1
  funext x
  by_cases hx : 0 < x.2 <;> simp [rankOneWallDensity, E, hx, a, indicator]

local notation "W" => productTestDomain U V
local notation "Tests" => 𝓓(W, ℝ)

/-- Pointwise derivative matching from the distribution equation and the
explicit regular formulas on tests supported off the wall. -/
theorem rankOneWallDerivative_eqOn_of_integral [μ.IsOpenPosMeasure]
    (C : LinearMap.BilinForm ℝ Z) (hC : C.Nondegenerate)
    {k : ℝ} (hk : k ≠ 0) (ev : ℂ) (S : 𝓓'(W, ℂ))
    (hS : ∀ f : Tests, S (k • rankOneRadialTransposeTest f + rankOneCentralLaplacianTest C hC f) =
      ev * S f) (hV : (0 : ℝ) ∈ V) {P N : Z × ℝ → ℂ}
    (hp : ContDiff ℝ ∞ P) (hn : ContDiff ℝ ∞ N)
    (hs : ∀ f : Tests, tsupport f ⊆ {x : Z × ℝ | x.2 ≠ 0} →
      S f = ∫ x, (f x : ℂ) * rankOneWallDensity P N x ∂μ.prod volume) :
    EqOn (rankOneWallDerivative P) (rankOneWallDerivative N) U := by
  have hi := (locallyIntegrable_rankOneWallDensity μ hp.continuous hn.continuous).locallyIntegrableOn
    (W : Set (Z × ℝ))
  refine rankOneWallDerivative_eqOn μ C hC hk ev S hi ?_ hS hV zero_lt_one
    ⟨hp, ?_⟩ ⟨hn, ?_⟩
  · intro f hf
    simp only [Distribution.ofFun_apply hi, Complex.real_smul, hs f hf]
  · intro t ht z _
    rw [one_mul, rankOneWallDensity_pos _ _ _ ht.1]
  · intro t ht z _
    rw [neg_one_mul, rankOneWallDensity_neg _ _ _ ht.1]

end Langlands.Archimedean
