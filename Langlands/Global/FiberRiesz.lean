import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Support
import Langlands.Global.ContinuousFiberDensity

/-! # Fiber measures from continuous densities of weighted integrals -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Topology
open scoped CompactlySupported

namespace Langlands.Global.WeilSiegel

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {q : X → Y} {μ : Measure X} {ρ : Measure Y}

/-- The weighted image of a real test has the specified density against the level measure. -/
def IsRealTestDensity (q : X → Y) (μ : Measure X) (ρ : Measure Y)
    (f : C_c(X, ℝ)) (D : C_c(Y, ℝ)) : Prop :=
  ∀ k : Y → ℝ, Continuous k → (∫ x, f x * k (q x) ∂μ) = ∫ y, D y * k y ∂ρ

variable {f g : C_c(X, ℝ)} {D E : C_c(Y, ℝ)}

omit [BorelSpace X] [BorelSpace Y] in
theorem IsRealTestDensity.smul (h : IsRealTestDensity q μ ρ f D) (a : ℝ) :
    IsRealTestDensity q μ ρ (a • f) (a • D) := by
  intro k hk
  change (∫ x, a * f x * k (q x) ∂μ) = ∫ y, a * D y * k y ∂ρ
  simp only [mul_assoc, integral_const_mul, h k hk]

omit [BorelSpace X] [BorelSpace Y] in
theorem IsRealTestDensity.mul (h : IsRealTestDensity q μ ρ f D) (hq : Continuous q)
    (w : Y → ℝ) (hw : Continuous w) :
    IsRealTestDensity q μ ρ
      ⟨⟨fun x => f x * w (q x), f.continuous.mul (hw.comp hq)⟩, f.hasCompactSupport.mul_right⟩
      ⟨⟨fun y => D y * w y, D.continuous.mul hw⟩, D.hasCompactSupport.mul_right⟩ := by
  intro k hk
  change (∫ x, f x * w (q x) * k (q x) ∂μ) = ∫ y, D y * w y * k y ∂ρ
  simp only [mul_assoc]
  exact h _ (hw.mul hk)

variable [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ρ]

theorem IsRealTestDensity.add (hf : IsRealTestDensity q μ ρ f D)
    (hg : IsRealTestDensity q μ ρ g E) (hq : Continuous q) :
    IsRealTestDensity q μ ρ (f + g) (D + E) := by
  intro k hk
  change (∫ x, (f x + g x) * k (q x) ∂μ) = ∫ y, (D y + E y) * k y ∂ρ
  simp only [add_mul]
  erw [integral_add ((f.continuous.mul (hk.comp hq)).integrable_of_hasCompactSupport
        (μ := μ) f.hasCompactSupport.mul_right)
      ((g.continuous.mul (hk.comp hq)).integrable_of_hasCompactSupport g.hasCompactSupport.mul_right),
    integral_add ((D.continuous.mul hk).integrable_of_hasCompactSupport
        (μ := ρ) D.hasCompactSupport.mul_right)
      ((E.continuous.mul hk).integrable_of_hasCompactSupport E.hasCompactSupport.mul_right),
    hf k hk, hg k hk]
  rfl

variable [ρ.IsOpenPosMeasure]

omit [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem IsRealTestDensity.nonneg (h : IsRealTestDensity q μ ρ f D) (hf : 0 ≤ f) : 0 ≤ D := by
  intro y
  change 0 ≤ D y
  by_contra! hneg
  let k := fun z => min (D z) 0
  have hk : Continuous k := D.continuous.min continuous_const
  have hp : 0 < ∫ z, D z * k z ∂ρ := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := y)
      (D.continuous.mul hk) D.hasCompactSupport.mul_right
    · intro z
      change 0 ≤ D z * min (D z) 0
      rcases le_total (D z) 0 with hz | hz
      · rw [min_eq_left hz]; exact mul_self_nonneg _
      · rw [min_eq_right hz, mul_zero]
    · exact mul_ne_zero hneg.ne (lt_of_le_of_lt (min_le_left _ _) hneg).ne
  rw [← h k hk] at hp
  exact hp.not_ge (integral_nonpos fun x => mul_nonpos_of_nonneg_of_nonpos (hf x) (min_le_right _ _))

omit [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem IsRealTestDensity.unique (h : IsRealTestDensity q μ ρ f D)
    (h' : IsRealTestDensity q μ ρ f E) : D = E := by
  ext y
  by_contra hne
  let k := fun z => D z - E z
  have hk : Continuous k := D.continuous.sub E.continuous
  have hp : 0 < ∫ z, k z * k z ∂ρ :=
    (hk.mul hk).integral_pos_of_hasCompactSupport_nonneg_nonzero
      ((D.hasCompactSupport.sub E.hasCompactSupport).mul_right)
      (fun z => mul_self_nonneg _) (x := y) (mul_self_ne_zero.mpr (sub_ne_zero.mpr hne))
  have he : (∫ z, k z * k z ∂ρ) = 0 := by
    change (∫ z, (D z - E z) * k z ∂ρ) = 0
    simp only [sub_mul]
    erw [integral_sub ((D.continuous.mul hk).integrable_of_hasCompactSupport
          (μ := ρ) D.hasCompactSupport.mul_right)
        ((E.continuous.mul hk).integrable_of_hasCompactSupport E.hasCompactSupport.mul_right),
      ← h k hk, ← h' k hk, sub_self]
  exact hp.ne' he

variable [LocallyCompactSpace X] [T2Space X]

/-- Evaluation of the density at a fixed level is a positive functional,
so Riesz representation produces a measure for every level. -/
theorem exists_real_fiber_measures (hq : Continuous q)
    (hd : ∀ f : C_c(X, ℝ), ∃ D, IsRealTestDensity q μ ρ f D) :
    ∃ ν : Y → Measure X, (∀ y, IsFiniteMeasureOnCompacts (ν y)) ∧
      ∀ f : C_c(X, ℝ), ∃ D, IsRealTestDensity q μ ρ f D ∧ ∀ y, (∫ x, f x ∂ν y) = D y := by
  choose d hd using hd
  let Λ : Y → C_c(X, ℝ) →ₚ[ℝ] ℝ := fun y => PositiveLinearMap.mk₀
    { toFun := fun f => d f y
      map_add' := fun f g => by rw [(hd (f+g)).unique ((hd f).add (hd g) hq)]; rfl
      map_smul' := fun a f => by rw [(hd (a • f)).unique ((hd f).smul a)]; rfl }
    (fun f hf => (hd f).nonneg hf y)
  exact ⟨fun y => RealRMK.rieszMeasure (Λ y), fun _ => inferInstance,
    fun f => ⟨d f, hd f, fun y => RealRMK.integral_rieszMeasure (Λ y) f⟩⟩

omit [IsFiniteMeasureOnCompacts μ] in
/-- Compatibility with weights pulled back from the target forces the
representing measures to be concentrated on the corresponding fibers. -/
theorem ae_level_of_real_test_density [SecondCountableTopology X] [LocallyCompactSpace Y]
    [T2Space Y] (hq : Continuous q) (ν : Y → Measure X) [∀ y, IsFiniteMeasureOnCompacts (ν y)]
    (hd : ∀ f : C_c(X, ℝ), ∃ D, IsRealTestDensity q μ ρ f D ∧ ∀ y, (∫ x, f x ∂ν y) = D y)
    (y : Y) : ∀ᵐ x ∂ν y, q x = y := by
  filter_upwards [Measure.support_mem_ae (μ := ν y)] with x hx
  by_contra hne
  obtain ⟨u,hu,-,hus,hun⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x)) isClosed_empty (disjoint_empty _)
  obtain ⟨w,hw,hw',-,hwn⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := q x)) (isClosed_singleton (x := y))
    (disjoint_singleton.mpr hne)
  let f : C_c(X, ℝ) := ⟨u,hus⟩
  let g : C_c(X, ℝ) := ⟨⟨fun z => f z * w (q z), f.continuous.mul (w.continuous.comp hq)⟩,
    f.hasCompactSupport.mul_right⟩
  obtain ⟨D,hD,-⟩ := hd f
  obtain ⟨E,hE,he⟩ := hd g
  have heq : (∫ z, g z ∂ν y) = 0 := by
    rw [he, hE.unique (hD.mul hq w w.continuous)]
    change D y * w y = 0
    rw [hw' (mem_singleton y), Pi.zero_apply, mul_zero]
  have hg : g x ≠ 0 := by
    change u x * w (q x) ≠ 0
    rw [hu (mem_singleton x), hw (mem_singleton (q x))]
    norm_num
  have hp := (Measure.mem_support_iff_forall x).mp hx (Function.support g)
    (g.continuous.continuousAt.eventually_ne hg)
  exact ((integral_pos_iff_support_of_nonneg (f := g)
    (fun z => mul_nonneg (hun z).1 (hwn (q z)).1)
    (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)).mpr hp).ne' heq

omit [LocallyCompactSpace X] [T2Space X] in
private theorem complex_weight_integral (u v : C_c(X, ℝ)) (k : X → ℂ) (hk : Continuous k) :
    (∫ x, ((u x : ℂ) + v x * Complex.I) * k x ∂μ) =
      (∫ x, (u x : ℂ) * k x ∂μ) + (∫ x, (v x : ℂ) * k x ∂μ) * Complex.I := by
  have hi (w : C_c(X, ℝ)) : Integrable (fun x => (w x : ℂ) * k x) μ :=
    ((Complex.continuous_ofReal.comp w.continuous).mul hk).integrable_of_hasCompactSupport
      (w.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right
  rw [← integral_mul_const, ← integral_add (hi u) ((hi v).mul_const _)]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp; ring)

omit [LocallyCompactSpace X] [T2Space X] [ρ.IsOpenPosMeasure] in
theorem IsRealTestDensity.complex_weight (hd : IsRealTestDensity q μ ρ f D)
    (hq : Continuous q) (k : Y → ℂ) (hk : Continuous k) :
    (∫ x, (f x : ℂ) * k (q x) ∂μ) = ∫ y, (D y : ℂ) * k y ∂ρ := by
  have hi : Integrable (fun x => (f x : ℂ) * k (q x)) μ :=
    ((Complex.continuous_ofReal.comp f.continuous).mul (hk.comp hq)).integrable_of_hasCompactSupport
      (f.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right
  have hj : Integrable (fun y => (D y : ℂ) * k y) ρ :=
    ((Complex.continuous_ofReal.comp D.continuous).mul hk).integrable_of_hasCompactSupport
      (D.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re hi, ← integral_re hj]
    simpa only [Function.comp_apply, RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hd _ (Complex.continuous_re.comp hk)
  · rw [← RCLike.im_eq_complex_im, ← integral_im hi, ← integral_im hj]
    simpa only [Function.comp_apply, RCLike.im_eq_complex_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] using hd _ (Complex.continuous_im.comp hk)

/-- Real densities for all compactly supported tests suffice for disintegration
of complex tests against continuous complex weights. -/
theorem exists_continuous_fiber_density [SecondCountableTopology X] [LocallyCompactSpace Y]
    [T2Space Y] (hq : Continuous q)
    (hd : ∀ f : C_c(X, ℝ), ∃ D, IsRealTestDensity q μ ρ f D) :
    ∃ ν : Y → Measure X, (∀ y, IsFiniteMeasureOnCompacts (ν y)) ∧
      HasContinuousFiberDensity q μ ρ ν := by
  obtain ⟨ν,hν,h⟩ := exists_real_fiber_measures hq hd
  refine ⟨ν,hν,ae_level_of_real_test_density hq ν h,?_⟩
  intro F hc hs
  let u : C_c(X, ℝ) := ⟨⟨fun x => (F x).re,Complex.continuous_re.comp hc⟩,hs.comp_left (g := Complex.re) rfl⟩
  let v : C_c(X, ℝ) := ⟨⟨fun x => (F x).im,Complex.continuous_im.comp hc⟩,hs.comp_left (g := Complex.im) rfl⟩
  obtain ⟨U,hU,hu⟩ := h u
  obtain ⟨V,hV,hv⟩ := h v
  have he (y : Y) : (∫ x, F x ∂ν y) = (U y : ℂ) + V y * Complex.I := by
    rw [← hu, ← hv]
    exact (integral_re_add_im (hc.integrable_of_hasCompactSupport (μ := ν y) hs)).symm
  simp only [he]
  refine ⟨by fun_prop, ?_⟩
  intro k hk
  rw [complex_weight_integral U V k hk, ← hU.complex_weight hq k hk, ← hV.complex_weight hq k hk]
  refine Eq.trans ?_ (complex_weight_integral (μ := μ) u v (fun x => k (q x)) (hk.comp hq))
  exact integral_congr_ae (ae_of_all _ fun x => congrArg (· * k (q x)) (Complex.re_add_im (F x)).symm)

end Langlands.Global.WeilSiegel
