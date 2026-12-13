import Langlands.Global.HermitianHyperbolicChart
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Smooth separated tests for a real hyperbolic chart -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Module Set Topology Filter
open Langlands.Shimura
open scoped ContDiff

namespace Langlands.Global.WeilSiegel

section Bump
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Normalize a smooth bump on the ambient space for integration along a map
which pulls compact subsets of the indicated neighborhood back to compact sets. -/
theorem exists_normalized_bump_along (μ : Measure X) [IsOpenPosMeasure μ]
    [IsFiniteMeasureOnCompacts μ] (p : X → E) (hp : Continuous p) (x : X) {U : Set E}
    (hU : U ∈ 𝓝 (p x)) (hK : ∀ K : Set E, IsCompact K → K ⊆ U → IsCompact (p ⁻¹' K)) :
    ∃ f : E → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∫ y, f (p y) ∂μ) = 1 := by
  obtain ⟨b, hbU, hbc, hbd, hbr, hbx⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
  have hc : HasCompactSupport (b ∘ p) := by
    refine (hK _ hbc hbU).of_isClosed_subset isClosed_closure ?_
    exact closure_minimal (fun y hy => subset_tsupport b (show b (p y) ≠ 0 from hy))
      (isClosed_closure.preimage hp)
  let c := ∫ y, b (p y) ∂μ
  have hpos : 0 < c := (hbd.continuous.comp hp).integral_pos_of_hasCompactSupport_nonneg_nonzero
    hc (fun y => (hbr (mem_range_self (p y))).1) (x := x) (by simp [hbx])
  let f : E → ℂ := fun z => ↑(c⁻¹ * b z)
  have hs : tsupport f ⊆ tsupport b := by
    apply closure_mono
    intro z hz h
    apply hz
    simp [f, show b z = 0 from h]
  refine ⟨f, Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hbd),
    IsCompact.of_isClosed_subset hbc isClosed_closure hs, hs.trans hbU, ?_⟩
  simp only [f, integral_complex_ofReal, integral_const_mul, show (∫ y, b (p y) ∂μ) = c from rfl,
    inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

end Bump

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

/-- Ambient smooth factors for the free, unit, skew and level coordinates.
The unit factor is supported inside the open set of units. -/
structure ChartTest (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] where
  free : A → ℂ
  unit : A → ℂ
  skew : A → ℂ
  level : A → ℂ
  free_smooth : ContDiff ℝ ∞ free
  unit_smooth : ContDiff ℝ ∞ unit
  skew_smooth : ContDiff ℝ ∞ skew
  level_smooth : ContDiff ℝ ∞ level
  free_compact : HasCompactSupport free
  unit_compact : HasCompactSupport unit
  skew_compact : HasCompactSupport skew
  level_compact : HasCompactSupport level
  unit_range : tsupport unit ⊆ range (Units.val : Aˣ → A)
  level_zero : level 0 = 1

namespace ChartTest

variable (T : ChartTest A)

/-- The factor on the free chart coordinates. -/
def separated (x : A) (y : Aˣ) (w : A) : ℂ := T.free x * (T.skew w * T.unit y)

section Normalize

variable [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- The separated factor can be chosen to have iterated integral one for any
skew subspace and Haar measures. -/
theorem exists_normalized (W : Submodule ℝ A) (dx : Measure A) (dw : Measure W) (dy : Measure Aˣ)
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure] :
    ∃ T : ChartTest A, (∫ x, ∫ w, ∫ y, T.separated x y w ∂dy ∂dw ∂dx) = 1 := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  obtain ⟨f, hf, hfc, _, hfi⟩ := exists_normalized_bump_along dx id continuous_id 0
    univ_mem (fun _ h _ => h)
  obtain ⟨g, hg, hgc, _, hgi⟩ := exists_normalized_bump_along dw (Subtype.val : W → A)
    continuous_subtype_val 0 univ_mem (fun _ h _ =>
      W.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage h)
  have hy : IsOpenEmbedding (Units.val : Aˣ → A) := Units.isOpenEmbedding_val
  obtain ⟨k, hk, hkc, hkr, hki⟩ := exists_normalized_bump_along dy Units.val hy.continuous 1
    (hy.isOpen_range.mem_nhds (mem_range_self _)) (fun _ h hs => hy.isInducing.isCompact_preimage' h hs)
  obtain ⟨b, _, hbc, hbd, _, hb⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (show (univ : Set A) ∈ 𝓝 0 from univ_mem)
  have hc : HasCompactSupport (fun x => (b x : ℂ)) := by
    refine IsCompact.of_isClosed_subset hbc isClosed_closure (closure_mono ?_)
    exact fun x hx h => hx (by simp [show b x = 0 from h])
  refine ⟨⟨f, k, g, fun x => b x, hf, hk, hg, Complex.ofRealCLM.contDiff.comp hbd,
    hfc, hkc, hgc, hc, hkr, by simp [hb]⟩, ?_⟩
  simp only [separated, integral_const_mul, hki, mul_one, hgi]
  exact hfi

end Normalize

variable (σ : AlgebraInvolution ℝ A) (q : A → A)

/-- The extension to all triples by the ambient unit bump, which vanishes
when the middle coordinate is singular. -/
def onTriples (p : A × A × A) : ℂ :=
  T.level (σ.hyperbolicValue q p.1 p.2.1 p.2.2) *
    (T.free p.1 * (T.skew (σ.hyperbolicSkew p.2.1 p.2.2) * T.unit p.2.1))

omit [FiniteDimensional ℝ A] in
theorem onTriples_unit (x : A) (y : Aˣ) (z : A) :
    T.onTriples σ q (x, y, z) = T.level (σ.hyperbolicValue q x y z) *
      T.separated x y (σ.hyperbolicSkew y z) := rfl

omit [FiniteDimensional ℝ A] in
theorem onTriples_singular (x y z : A) (hy : ¬ IsUnit y) :
    T.onTriples σ q (x, y, z) = 0 := by
  have h : T.unit y = 0 := by
    by_contra hn
    exact hy (T.unit_range (subset_tsupport _ hn))
  simp [onTriples, h]

theorem smooth_onTriples (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (T.onTriples σ q) := by
  have hi : ContDiff ℝ ∞ σ := σ.linear.toContinuousLinearMap.contDiff
  unfold onTriples AlgebraInvolution.hyperbolicValue AlgebraInvolution.hyperbolicSkew
  refine (T.level_smooth.comp ?_).mul ((T.free_smooth.comp contDiff_fst).mul
    ((T.skew_smooth.comp ?_).mul (T.unit_smooth.comp (contDiff_fst.comp contDiff_snd))))
  all_goals fun_prop

/-- The full support is compact because one recovers the last coordinate
continuously from the four bounded chart coordinates on the unit patch. -/
theorem compact_onTriples (hq : Continuous q) : HasCompactSupport (T.onTriples σ q) := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  have hy : IsOpenEmbedding (Units.val : Aˣ → A) := Units.isOpenEmbedding_val
  have hu := hy.isInducing.isCompact_preimage' T.unit_compact T.unit_range
  let K := tsupport T.free ×ˢ (Units.val ⁻¹' tsupport T.unit) ×ˢ
    tsupport T.level ×ˢ tsupport T.skew
  have hK : IsCompact K := IsCompact.prod T.free_compact
    (hu.prod (IsCompact.prod T.level_compact T.skew_compact))
  let Φ : A × Aˣ × A × A → A × A × A := fun p =>
    (p.1, p.2.1, σ.hyperbolicLast q p.2.2.1 p.1 p.2.1 p.2.2.2)
  have hi := σ.linear.continuous_of_finiteDimensional
  have hΦ : Continuous Φ := by
    have hinv : Continuous (fun y : Aˣ => (↑(σ.units y)⁻¹ : A)) := by
      simp only [← σ.units_inv, AlgebraInvolution.units_val]
      exact hi.comp (hy.continuous.comp continuous_inv)
    unfold Φ AlgebraInvolution.hyperbolicLast
    exact continuous_fst.prodMk ((hy.continuous.comp continuous_snd.fst).prodMk
      ((hinv.comp continuous_snd.fst).mul (by fun_prop)))
  have hs : Function.support (T.onTriples σ q) ⊆ Φ '' K := by
    rintro ⟨x, y, z⟩ h
    simp only [Function.mem_support, onTriples, ne_eq, mul_eq_zero, not_or] at h
    have hu' := subset_tsupport T.unit h.2.2.2
    obtain ⟨u, rfl⟩ := T.unit_range hu'
    refine ⟨(x, u, σ.hyperbolicValue q x u z, σ.hyperbolicSkew u z),
      ⟨subset_tsupport _ h.2.1, hu', subset_tsupport _ h.1, subset_tsupport _ h.2.2.1⟩, ?_⟩
    simp only [Φ, AlgebraInvolution.hyperbolicLast_value_skew]
  exact (hK.image hΦ).of_isClosed_subset isClosed_closure (closure_minimal hs (hK.image hΦ).isClosed)

/-- The corresponding real Schwartz function on the ambient space of triples. -/
def schwartz (hq : ContDiff ℝ ∞ q) : SchwartzMap (A × A × A) ℂ :=
  (T.compact_onTriples σ q hq.continuous).toSchwartzMap (T.smooth_onTriples σ q hq)

end ChartTest

end Langlands.Global.WeilSiegel
