import Langlands.Analysis.OneParameterExponential
import Langlands.Analysis.CompactGroupAverage
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Gårding vectors of representations of groups in Banach algebras -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Topology Filter NormedSpace
open scoped ContDiff

namespace Langlands.Analysis

section Quotient

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Mathlib's Fréchet derivative `fderiv ℝ F` at `b * exp (s Z) * a`, applied to the direction
`b * (Z * exp (s Z)) * a`. For `F` of class `C¹` this is the derivative in `s` of
`F (b * exp (s Z) * a)` (`hasDerivAt_testDerivFamily`); for non-differentiable `F` it is only
this formal expression. -/
def testDerivFamily (F : 𝔸 → ℂ) (Z b a : 𝔸) (s : ℝ) : ℂ :=
  fderiv ℝ F (b * exp (s • Z) * a) (b * (Z * exp (s • Z)) * a)

/-- The interval integral `∫₀¹ testDerivFamily F Z b a (t u) du`. For `F` of class `C¹` it equals
the difference quotient `t⁻¹ (F (b exp (t Z) a) - F (b a))` when `t ≠ 0` (`testQuotient_eq`) and
depends continuously on `(t, b, a)` (`continuous_testQuotient`), so it extends that quotient
continuously to `t = 0`. -/
def testQuotient (F : 𝔸 → ℂ) (Z : 𝔸) (t : ℝ) (b a : 𝔸) : ℂ :=
  ∫ u in (0 : ℝ)..1, testDerivFamily F Z b a (t * u)

theorem hasDerivAt_testDerivFamily {F : 𝔸 → ℂ} (hF : ContDiff ℝ 1 F) (Z b a : 𝔸) (s : ℝ) :
    HasDerivAt (fun s : ℝ => F (b * exp (s • Z) * a)) (testDerivFamily F Z b a s) s := by
  have hin : HasDerivAt (fun s : ℝ => b * exp (s • Z) * a) (b * (Z * exp (s • Z)) * a) s :=
    ((hasDerivAt_exp_smul_const' Z s).const_mul b).mul_const a
  exact ((hF.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s hin

theorem continuous_testDerivFamily {F : 𝔸 → ℂ} (hF : ContDiff ℝ 1 F) (Z : 𝔸) :
    Continuous fun p : (𝔸 × 𝔸) × ℝ => testDerivFamily F Z p.1.1 p.1.2 p.2 := by
  have hexp0 : Continuous fun s : ℝ => exp (s • Z) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_exp_smul_const' Z s).continuousAt
  have hexp : Continuous fun p : (𝔸 × 𝔸) × ℝ => exp (p.2 • Z) := hexp0.comp continuous_snd
  have hd := hF.continuous_fderiv one_ne_zero
  unfold testDerivFamily
  exact (hd.comp ((continuous_fst.comp continuous_fst).mul hexp |>.mul
    (continuous_snd.comp continuous_fst))).clm_apply
    (((continuous_fst.comp continuous_fst).mul (continuous_const.mul hexp)).mul
      (continuous_snd.comp continuous_fst))

theorem continuous_testQuotient {F : 𝔸 → ℂ} (hF : ContDiff ℝ 1 F) (Z : 𝔸) :
    Continuous fun p : ℝ × 𝔸 × 𝔸 => testQuotient F Z p.1 p.2.1 p.2.2 := by
  unfold testQuotient
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × 𝔸 × 𝔸) (u : ℝ) => testDerivFamily F Z p.2.1 p.2.2 (p.1 * u)) ?_ 0 1
  exact (continuous_testDerivFamily hF Z).comp
    ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_fst).mul continuous_snd))

theorem testQuotient_eq {F : 𝔸 → ℂ} (hF : ContDiff ℝ 1 F) (Z : 𝔸) {t : ℝ} (ht : t ≠ 0)
    (b a : 𝔸) :
    testQuotient F Z t b a = (t⁻¹ : ℂ) * (F (b * exp (t • Z) * a) - F (b * a)) := by
  have hc : Continuous (testDerivFamily F Z b a) := by
    exact (continuous_testDerivFamily hF Z).comp
      (continuous_const.prodMk continuous_id : Continuous fun s : ℝ => ((b, a), s))
  unfold testQuotient
  rw [intervalIntegral.integral_comp_mul_left (testDerivFamily F Z b a) ht, mul_zero, mul_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_testDerivFamily hF Z b a s) (hc.intervalIntegrable _ _)]
  simp [Complex.real_smul]

omit [CompleteSpace 𝔸] in
theorem testQuotient_zero (F : 𝔸 → ℂ) (Z b a : 𝔸) :
    testQuotient F Z 0 b a = fderiv ℝ F (b * a) (b * Z * a) := by
  simp [testQuotient, testDerivFamily, mul_assoc]

omit [CompleteSpace 𝔸] in
theorem testQuotient_eq_zero {F : 𝔸 → ℂ} (Z : 𝔸) {t : ℝ} {b a : 𝔸}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, b * exp ((t * u) • Z) * a ∉ tsupport F) :
    testQuotient F Z t b a = 0 := by
  unfold testQuotient
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine integral_eq_zero_of_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun u hu => ?_
  have hnot := h u (Ioc_subset_Icc_self hu)
  simp only [testDerivFamily, Pi.zero_apply]
  rw [fderiv_of_notMem_tsupport ℝ hnot]
  rfl

end Quotient

section ExpHelpers

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem exp_add_of_commute_real {x y : 𝔸} (h : Commute x y) : exp (x + y) = exp x * exp y :=
  Langlands.Analysis.OneParameter.exp_add_of_commute_real h

theorem exp_mul_exp_neg_real (x : 𝔸) : exp x * exp (-x) = 1 := by
  rw [← exp_add_of_commute_real (Commute.neg_right (Commute.refl x)), add_neg_cancel, exp_zero]

theorem exp_neg_mul_exp_real (x : 𝔸) : exp (-x) * exp x = 1 := by
  rw [← exp_add_of_commute_real (Commute.neg_left (Commute.refl x)), neg_add_cancel, exp_zero]

theorem continuous_exp_smul (Z : 𝔸) : Continuous fun s : ℝ => exp (s • Z) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_exp_smul_const' Z s).continuousAt

end ExpHelpers

section ScalarHelpers

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

theorem real_smul_eq_ofReal_smul (r : ℝ) (x : V) : r • x = (r : ℂ) • x := by
  rw [← smul_one_smul ℂ r x, Complex.real_smul, mul_one]

end ScalarHelpers

section Garding

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [UniformSpace V] [IsUniformAddGroup V] [ContinuousSMul ℂ V] [LocallyConvexSpace ℝ V]
  [T2Space V] [CompleteSpace V]
variable (π : G →* (V →L[ℂ] V)) (j : G →* 𝔸)

/-- The Gårding vector `∫_G F(j g) π(g) w dg` of a function `F` on `𝔸`. -/
def gardingVector (F : 𝔸 → ℂ) (w : V) : V :=
  weakIntegral μ fun g => F (j g) • π g w

/-- Test functions for Gårding vectors: smooth, compactly supported, with support in the units. -/
def IsGardingTest (F : 𝔸 → ℂ) : Prop :=
  ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ {a | IsUnit a}

/-- Mathlib's Fréchet derivative of `F` at `a` applied to `Y * a`, that is `a ↦ dF_a (Y a)`, the
derivative of `F` along the right-invariant vector field `a ↦ Y a` when `F` is differentiable. -/
def leftDeriv (Y : 𝔸) (F : 𝔸 → ℂ) (a : 𝔸) : ℂ :=
  fderiv ℝ F a (Y * a)

variable {μ π j}

omit [CompleteSpace 𝔸] in
theorem tsupport_leftDeriv_subset (Y : 𝔸) (F : 𝔸 → ℂ) : tsupport (leftDeriv Y F) ⊆ tsupport F :=
  (closure_mono fun a ha => by
    by_contra h
    exact ha (by simp [leftDeriv, show fderiv ℝ F a = 0 from by
      simpa using h])).trans (tsupport_fderiv_subset ℝ)

omit [CompleteSpace 𝔸] in
theorem IsGardingTest.leftDeriv {F : 𝔸 → ℂ} (hF : IsGardingTest F) (Y : 𝔸) :
    IsGardingTest (leftDeriv Y F) :=
  ⟨(contDiff_infty_iff_fderiv.1 hF.1).2.clm_apply (contDiff_const.mul contDiff_id),
    hF.2.1.of_isClosed_subset (isClosed_tsupport _) (tsupport_leftDeriv_subset Y F),
    (tsupport_leftDeriv_subset Y F).trans hF.2.2⟩

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [BorelSpace G] [Module ℝ V] [IsScalarTower ℝ ℂ V] [ContinuousSMul ℂ V]
  [LocallyConvexSpace ℝ V] [T2Space V] [CompleteSpace V] in
/-- For a left-invariant measure `μ`, if `y` is a weak integral of `g ↦ F(j g) π(g) w`, then `π x y`
is a weak integral of `g ↦ F(j x⁻¹ j g) π(g) w`: translating a Gårding integral by `π x` translates
the test function. -/
theorem HasWeakIntegral.garding_translate [MeasurableMul G] [μ.IsMulLeftInvariant]
    {F : 𝔸 → ℂ} {w y : V} (h : HasWeakIntegral μ (fun g => F (j g) • π g w) y) (x : G) :
    HasWeakIntegral μ (fun g => F (j x⁻¹ * j g) • π g w) (π x y) := by
  refine (hasWeakIntegral_comp_mul_left_iff (F := fun g => F (j x⁻¹ * j g) • π g w) x).1 ?_
  refine (h.map (π x)).congr_ae (Eventually.of_forall fun g => ?_)
  change π x (F (j g) • π g w) = F (j x⁻¹ * j (x * g)) • π (x * g) w
  rw [← map_mul j, inv_mul_cancel_left, map_mul π, map_smul]
  rfl

omit [NormedAlgebra ℝ 𝔸] [IsTopologicalGroup G] [CompleteSpace 𝔸] in
theorem hasWeakIntegral_gardingVector [IsFiniteMeasureOnCompacts μ]
    (hπ : Continuous fun p : G × V => π p.1 p.2) (hj : Continuous j) {F : 𝔸 → ℂ}
    (hF : Continuous F) (hFj : IsCompact (j ⁻¹' tsupport F)) (w : V) :
    HasWeakIntegral μ (fun g => F (j g) • π g w) (gardingVector μ π j F w) :=
  hasWeakIntegral_weakIntegral_of_continuous_hasCompactSupport
    ((hF.comp hj).smul (continuous_orbit hπ w))
    (HasCompactSupport.intro hFj fun g hg => by
      rw [image_eq_zero_of_notMem_tsupport (show j g ∉ tsupport F from hg), zero_smul])

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem map_gardingVector [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hπ : Continuous fun p : G × V => π p.1 p.2) (hj : Continuous j) {F : 𝔸 → ℂ}
    (hF : Continuous F) (hFj : IsCompact (j ⁻¹' tsupport F)) (w : V) (x : G) :
    π x (gardingVector μ π j F w) = gardingVector μ π j (fun a => F (j x⁻¹ * a)) w :=
  (((hasWeakIntegral_gardingVector hπ hj hF hFj w).garding_translate x).weakIntegral_eq).symm

omit [IsTopologicalGroup G] [CompleteSpace 𝔸] in
theorem IsGardingTest.hasWeakIntegral [IsFiniteMeasureOnCompacts μ]
    (hπ : Continuous fun p : G × V => π p.1 p.2) (hj : Continuous j)
    (hjp : ∀ C : Set 𝔸, IsCompact C → C ⊆ {a | IsUnit a} → IsCompact (j ⁻¹' C))
    {F : 𝔸 → ℂ} (hF : IsGardingTest F) (w : V) :
    HasWeakIntegral μ (fun g => F (j g) • π g w) (gardingVector μ π j F w) :=
  hasWeakIntegral_gardingVector hπ hj hF.1.continuous (hjp _ hF.2.1 hF.2.2) w

section Density

omit [CompleteSpace 𝔸] in
/-- Gårding vectors of `w` approximate `w`. Assume that `𝔸` is finite-dimensional, that `μ` is
finite on compact sets and positive on nonempty open sets, that `π` acts jointly continuously, that
`j` is inducing, and that the preimage under `j` of every compact set of units of `𝔸` is compact.
Then `w` lies in the closure of the Gårding vectors `gardingVector μ π j F w` with `F` a Gårding
test function. -/
theorem mem_closure_gardingVector [FiniteDimensional ℝ 𝔸] [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] (hπ : Continuous fun p : G × V => π p.1 p.2)
    (hji : Topology.IsInducing j)
    (hjp : ∀ C : Set 𝔸, IsCompact C → C ⊆ {a | IsUnit a} → IsCompact (j ⁻¹' C)) (w : V) :
    w ∈ closure {x | ∃ F, IsGardingTest F ∧ x = gardingVector μ π j F w} := by
  have hj : Continuous j := hji.continuous
  rw [mem_closure_iff_nhds]
  intro N hN
  have hN0 : (fun x => x + w) ⁻¹' N ∈ 𝓝 (0 : V) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hN)
  obtain ⟨p, hp, hpN⟩ := exists_continuous_seminorm_ball_subset hN0
  set q : G → ℝ := fun g => p (π g w - w) + p (Complex.I • (π g w - w)) with hqdef
  have hq : Continuous q :=
    (continuous_seminorm_add_I p hp).comp ((continuous_orbit hπ w).sub continuous_const)
  have hq1 : q 1 = 0 := by simp [hqdef]
  have hqN : {g | q g < 1 / 2} ∈ 𝓝 (1 : G) :=
    hq.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by rw [hq1]; norm_num))
  rw [hji.nhds_eq_comap, map_one, mem_comap] at hqN
  obtain ⟨U, hU, hUq⟩ := hqN
  have hunits : {a : 𝔸 | IsUnit a} ∈ 𝓝 (1 : 𝔸) := by simpa using Units.nhds (1 : 𝔸ˣ)
  obtain ⟨f, hfs, hfc, hfd, hfr, hf1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (inter_mem hU hunits)
  have hf0 : ∀ a, 0 ≤ f a := fun a => (hfr (mem_range_self a)).1
  have hfjc : HasCompactSupport fun g => f (j g) :=
    HasCompactSupport.intro (hjp _ hfc (hfs.trans inter_subset_right)) fun g hg => by
      exact image_eq_zero_of_notMem_tsupport (show j g ∉ tsupport f from hg)
  set m : ℝ := ∫ g, f (j g) ∂μ with hmdef
  have hm : 0 < m := (hfd.continuous.comp hj).integral_pos_of_hasCompactSupport_nonneg_nonzero
    hfjc (fun g => hf0 _) (x := 1) (by simp [hf1])
  set F : 𝔸 → ℂ := fun a => ((f a / m : ℝ) : ℂ) with hFdef
  have hsuppF : Function.support F ⊆ Function.support f := fun a ha h0 => ha (by simp [hFdef, h0])
  have hF : IsGardingTest F :=
    ⟨Complex.ofRealCLM.contDiff.comp (hfd.div_const m),
      hfc.of_isClosed_subset (isClosed_tsupport _) (closure_mono hsuppF),
      (closure_mono hsuppF).trans (hfs.trans inter_subset_right)⟩
  have hFj : Continuous fun g => F (j g) := hF.1.continuous.comp hj
  have hFjc : HasCompactSupport fun g => F (j g) :=
    HasCompactSupport.intro (hjp _ hF.2.1 hF.2.2) fun g hg =>
      image_eq_zero_of_notMem_tsupport (show j g ∉ tsupport F from hg)
  have hFint : ∫ g, F (j g) ∂μ = 1 := by
    change ∫ g, ((f (j g) / m : ℝ) : ℂ) ∂μ = 1
    rw [integral_complex_ofReal, integral_div, ← hmdef, div_self hm.ne', Complex.ofReal_one]
  have hdiff := (hF.hasWeakIntegral (μ := μ) hπ hj hjp w).sub
    (hasWeakIntegral_smul_const (hFj.integrable_of_hasCompactSupport hFjc) w)
  rw [hFint, one_smul] at hdiff
  have hcont : Continuous fun g => p (F (j g) • π g w - F (j g) • w) :=
    hp.comp ((hFj.smul (continuous_orbit hπ w)).sub (hFj.smul continuous_const))
  have hint : Integrable (fun g => p (F (j g) • π g w - F (j g) • w)) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro (hjp _ hF.2.1 hF.2.2)
      fun g hg => by
        simp [image_eq_zero_of_notMem_tsupport (show j g ∉ tsupport F from hg)])
  have hbound : ∀ g, p (F (j g) • π g w - F (j g) • w) ≤ f (j g) / m * (1 / 2) := by
    intro g
    rw [← smul_sub]
    refine (seminorm_complex_smul_le p _ _).trans ?_
    have hnorm : ‖F (j g)‖ = f (j g) / m := by
      rw [hFdef, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hf0 _) hm.le)]
    rw [hnorm]
    by_cases hfg : f (j g) = 0
    · simp [hfg]
    · refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hf0 _) hm.le)
      have hgU : j g ∈ U := (hfs (subset_tsupport f hfg)).1
      exact (hUq hgU).le
  have hle := hdiff.seminorm_le p hp hint
  have hlt : p (gardingVector μ π j F w - w) < 1 := by
    refine lt_of_le_of_lt (hle.trans (integral_mono hint
      (((hfd.continuous.comp hj).integrable_of_hasCompactSupport hfjc).div_const m |>.mul_const _)
      hbound)) ?_
    rw [integral_mul_const, integral_div]
    change m / m * (1 / 2) < 1
    rw [div_self hm.ne']
    norm_num
  refine ⟨gardingVector μ π j F w, ?_, F, hF, rfl⟩
  simpa using hpN _ hlt

end Density

section Derivative

variable [FiniteDimensional ℝ 𝔸]
variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
variable (j) (ι : K →* G)

/-- The coordinates, in the basis `Module.finBasis ℝ 𝔸`, of `j(ι k)⁻¹ Z j(ι k)`, as continuous
functions of `k`. -/
def adjointCoord (hjι : Continuous fun k => j (ι k)) (Z : 𝔸) (i : Fin (Module.finrank ℝ 𝔸)) :
    C(K, ℂ) where
  toFun k := ((Module.finBasis ℝ 𝔸).coord i (j (ι k⁻¹) * Z * j (ι k)) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp
    ((LinearMap.continuous_of_finiteDimensional _).comp
      (((hjι.comp continuous_inv).mul continuous_const).mul hjι))

variable {j ν}

/-- The derivative along `X` of the average `v = ∫_K c(k) π(ι k) y dk` of a Gårding vector `y =
gardingVector μ π j F w`. Assume that `μ` is left-invariant and finite on compact sets, `ν` is a
left-invariant probability measure on the compact group `K`, `π` acts jointly continuously, `j` and
`ι` are continuous, the preimage under `j` of every compact set of units of `𝔸` is compact, `F` is a
Gårding test function, and `j (e t) = exp (t X)` for all `t`. Then `t⁻¹ (π (e t) v - v)` tends, as
`t → 0` with `t ≠ 0`, to `∑ᵢ ∫_K c(k) aᵢ(k) π(ι k) yᵢ dk`, where `aᵢ = adjointCoord j ι _ (-X) i`
and `yᵢ` is the Gårding vector of `leftDeriv (Module.finBasis ℝ 𝔸 i) F`. -/
theorem tendsto_compactAverage_gardingVector [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] [ν.IsMulLeftInvariant]
    (hπ : Continuous fun p : G × V => π p.1 p.2) (hj : Continuous j)
    (hjp : ∀ C : Set 𝔸, IsCompact C → C ⊆ {a | IsUnit a} → IsCompact (j ⁻¹' C))
    (hι : Continuous ι) {F : 𝔸 → ℂ} (hF : IsGardingTest F) {X : 𝔸} {e : ℝ → G}
    (he : ∀ t, j (e t) = exp (t • X)) (c : C(K, ℂ)) (w : V) :
    Tendsto (fun t : ℝ => t⁻¹ • (π (e t) (compactAverage ν (π.comp ι) c (gardingVector μ π j F w)) -
        compactAverage ν (π.comp ι) c (gardingVector μ π j F w))) (𝓝[≠] 0)
      (𝓝 (∑ i, compactAverage ν (π.comp ι) (c * adjointCoord j ι (hj.comp hι) (-X) i)
        (gardingVector μ π j (leftDeriv (Module.finBasis ℝ 𝔸 i) F) w))) := by
  set σ := π.comp ι with hσdef
  have hσ : Continuous fun p : K × V => σ p.1 p.2 :=
    hπ.comp ((hι.comp continuous_fst).prodMk continuous_snd)
  set y := gardingVector μ π j F w with hydef
  set v := compactAverage ν σ c y with hvdef
  set Z : 𝔸 := -X with hZ
  set b : K → 𝔸 := fun k => j (ι k⁻¹) with hbdef
  have hb : Continuous b := (hj.comp hι).comp continuous_inv
  have hF1 : ContDiff ℝ 1 F := hF.1.of_le (by exact_mod_cast le_top)
  have hY := hF.hasWeakIntegral (μ := μ) hπ hj hjp w
  have hjb : ∀ k, j (ι k) * b k = 1 := fun k => by
    simp only [hbdef, ← map_mul, mul_inv_cancel, map_one]
  have hjinv : ∀ t, j (e t)⁻¹ = exp (t • Z) := fun t => by
    have h1 : j (e t)⁻¹ * j (e t) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h3 : exp (t • X) * exp (t • Z) = 1 := by
      rw [hZ, smul_neg]; exact exp_mul_exp_neg_real _
    calc j (e t)⁻¹ = j (e t)⁻¹ * (exp (t • X) * exp (t • Z)) := by rw [h3, mul_one]
      _ = (j (e t)⁻¹ * j (e t)) * exp (t • Z) := by rw [he, mul_assoc]
      _ = exp (t • Z) := by rw [h1, one_mul]
  -- The family of Gårding vectors of difference quotients.
  set Φ : ℝ → K → V := fun t k => gardingVector μ π j (testQuotient F Z t (b k)) w with hΦdef
  have hΦt : ∀ t, t ≠ 0 → ∀ k, Φ t k = (t⁻¹ : ℂ) • (π (e t) (σ k y) - σ k y) := by
    intro t ht k
    have hx₁ : j (e t * ι k)⁻¹ = b k * exp (t • Z) := by
      simp only [hbdef, mul_inv_rev, map_mul, hjinv, map_inv]
    have hx₂ : j (ι k)⁻¹ = b k := by simp only [hbdef, map_inv]
    have h := ((hY.garding_translate (e t * ι k)).sub (hY.garding_translate (ι k))).const_smul
      (t⁻¹ : ℂ)
    have h' : HasWeakIntegral μ (fun g => testQuotient F Z t (b k) (j g) • π g w)
        ((t⁻¹ : ℂ) • (π (e t * ι k) y - π (ι k) y)) := by
      refine h.congr_ae (Eventually.of_forall fun g => ?_)
      simp only [hx₁, hx₂]
      rw [testQuotient_eq hF1 Z ht, mul_smul, sub_smul]
    have h'' : Φ t k = (t⁻¹ : ℂ) • (π (e t * ι k) y - π (ι k) y) := h'.weakIntegral_eq
    rw [h'', map_mul π]
    rfl
  -- The averaged family and its relation to the difference quotients.
  set Ψ : ℝ → V := fun t => weakIntegral ν (fun k => c k • Φ t k) with hΨdef
  have hv : HasWeakIntegral ν (fun k => c k • σ k y) v :=
    hasWeakIntegral_compactAverage (μ := ν) hσ c y
  have hΨt : ∀ t, t ≠ 0 → Ψ t = t⁻¹ • (π (e t) v - v) := by
    intro t ht
    have h := ((hv.map (π (e t))).sub hv).const_smul (t⁻¹ : ℂ)
    rw [real_smul_eq_ofReal_smul, Complex.ofReal_inv]
    refine (h.congr_ae (Eventually.of_forall fun k => ?_)).weakIntegral_eq
    change (t⁻¹ : ℂ) • (π (e t) (c k • σ k y) - c k • σ k y) = c k • Φ t k
    rw [hΦt t ht k, map_smul, ← smul_sub, smul_comm]
  -- A compact set of `G` containing the supports of all the integrands.
  set C𝔸 : Set 𝔸 := (fun q : ℝ × K × 𝔸 => exp (q.1 • X) * j (ι q.2.1) * q.2.2) ''
    (Icc (-1) 1 ×ˢ univ ×ˢ tsupport F) with hC𝔸
  have hC𝔸c : IsCompact C𝔸 :=
    (isCompact_Icc.prod (isCompact_univ.prod hF.2.1)).image
      ((((continuous_exp_smul X).comp continuous_fst).mul
        ((hj.comp hι).comp (continuous_fst.comp continuous_snd))).mul
        (continuous_snd.comp continuous_snd))
  have hC𝔸u : C𝔸 ⊆ {a | IsUnit a} := by
    rintro _ ⟨⟨s, k, a⟩, ⟨-, -, ha⟩, rfl⟩
    have hjb' : b k * j (ι k) = 1 := by simp only [hbdef, ← map_mul, inv_mul_cancel, map_one]
    have h1 : IsUnit (exp (s • X)) :=
      ⟨⟨_, _, exp_mul_exp_neg_real (s • X), exp_neg_mul_exp_real (s • X)⟩, rfl⟩
    have h2 : IsUnit (j (ι k)) := ⟨⟨_, _, hjb k, hjb'⟩, rfl⟩
    exact (h1.mul h2).mul (hF.2.2 ha)
  have hCG : IsCompact (j ⁻¹' C𝔸) := hjp _ hC𝔸c hC𝔸u
  have hvanish : ∀ p : Icc (-1 : ℝ) 1 × K, ∀ g ∉ j ⁻¹' C𝔸,
      testQuotient F Z (p.1 : ℝ) (b p.2) (j g) • π g w = 0 := by
    rintro ⟨⟨t, ht⟩, k⟩ g hg
    have hq : ∀ u ∈ Icc (0 : ℝ) 1, b k * exp ((t * u) • Z) * j g ∉ tsupport F := by
      intro u hu hmem
      apply hg
      refine ⟨(t * u, k, b k * exp ((t * u) • Z) * j g), ⟨⟨?_, ?_⟩, mem_univ _, hmem⟩, ?_⟩
      · nlinarith [mul_nonneg (show 0 ≤ t + 1 by linarith [ht.1]) hu.1, hu.2]
      · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) hu.1, hu.2]
      · show exp ((t * u) • X) * j (ι k) * (b k * exp ((t * u) • Z) * j g) = j g
        calc _ = exp ((t * u) • X) * (j (ι k) * b k) * exp ((t * u) • Z) * j g := by
              simp only [mul_assoc]
          _ = j g := by
              rw [hjb, mul_one, hZ, smul_neg, exp_mul_exp_neg_real, one_mul]
    rw [testQuotient_eq_zero Z hq, zero_smul]
  have hΦc : Continuous fun p : Icc (-1 : ℝ) 1 × K => Φ p.1 p.2 := by
    refine continuous_weakIntegral_of_continuous_uncurry (μ := μ)
      (F := fun (p : Icc (-1 : ℝ) 1 × K) g => testQuotient F Z (p.1 : ℝ) (b p.2) (j g) • π g w)
      hCG hvanish ?_
    exact ((continuous_testQuotient hF1 Z).comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        ((hb.comp (continuous_snd.comp continuous_fst)).prodMk (hj.comp continuous_snd)))).smul
      ((continuous_orbit hπ w).comp continuous_snd)
  have hΨc : Continuous fun t : Icc (-1 : ℝ) 1 => Ψ t := by
    refine continuous_weakIntegral_of_continuous_uncurry (μ := ν) (C := univ)
      (F := fun (t : Icc (-1 : ℝ) 1) k => c k • Φ t k) isCompact_univ
      (fun _ _ h => absurd (mem_univ _) h) ?_
    exact (c.continuous.comp continuous_snd).smul hΦc
  have hΨat : ContinuousAt Ψ 0 :=
    (continuousOn_iff_continuous_domRestrict.2 hΨc).continuousAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
  -- The value at `0`.
  have hD : ∀ i, HasWeakIntegral μ
      (fun g => leftDeriv (Module.finBasis ℝ 𝔸 i) F (j g) • π g w)
      (gardingVector μ π j (leftDeriv (Module.finBasis ℝ 𝔸 i) F) w) :=
    fun i => (hF.leftDeriv _).hasWeakIntegral hπ hj hjp w
  have hΦ0 : ∀ k, Φ 0 k = ∑ i, adjointCoord j ι (hj.comp hι) Z i k •
      σ k (gardingVector μ π j (leftDeriv (Module.finBasis ℝ 𝔸 i) F) w) := by
    intro k
    have h := HasWeakIntegral.finset_sum Finset.univ fun i _ =>
      ((hD i).garding_translate (ι k)).const_smul (adjointCoord j ι (hj.comp hι) Z i k)
    refine (h.congr_ae (Eventually.of_forall fun g => ?_)).weakIntegral_eq
    have hbk : j (ι k)⁻¹ = b k := by simp only [hbdef, map_inv]
    have hsplit : b k * Z * j g = (b k * Z * j (ι k)) * (b k * j g) := by
      calc b k * Z * j g = b k * Z * ((j (ι k) * b k) * j g) := by rw [hjb, one_mul]
        _ = _ := by simp only [mul_assoc]
    simp only [smul_smul, ← Finset.sum_smul, hbk]
    congr 1
    rw [testQuotient_zero, hsplit, ← (Module.finBasis ℝ 𝔸).sum_repr (b k * Z * j (ι k)),
      Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_smul, Complex.real_smul]
    rfl
  have hΨ0 : Ψ 0 = ∑ i, compactAverage ν σ (c * adjointCoord j ι (hj.comp hι) Z i)
      (gardingVector μ π j (leftDeriv (Module.finBasis ℝ 𝔸 i) F) w) := by
    have h := HasWeakIntegral.finset_sum Finset.univ fun i _ =>
      hasWeakIntegral_compactAverage (μ := ν) hσ (c * adjointCoord j ι (hj.comp hι) Z i)
        (gardingVector μ π j (leftDeriv (Module.finBasis ℝ 𝔸 i) F) w)
    refine (h.congr_ae (Eventually.of_forall fun k => ?_)).weakIntegral_eq
    simp only [hΦ0, Finset.smul_sum, smul_smul, ContinuousMap.mul_apply]
  have hlim := (hΨat.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun t ht => hΨt t ht)
  rw [hΨ0] at hlim
  exact hlim

end Derivative

end Garding

end Langlands.Analysis
