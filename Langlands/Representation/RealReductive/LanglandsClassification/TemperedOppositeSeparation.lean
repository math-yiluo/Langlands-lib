import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UrysohnsLemma

/-!
# Detecting a positive density through an injective map to a compact space

Let `a` be a continuous integrable real function on a locally compact space `X` with
`a(x₀) > 0`, and let `π : X → Y` be a continuous injective map to a compact Hausdorff space.
Then some continuous `h : Y → [0, 1]` has `∫ h(π x) a(x) dμ(x) > 0`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TemperedOpposite

open MeasureTheory Set

/-- **Separation through an injective map.** If `a` is continuous and integrable with
`a(x₀) > 0`, and `π : X → Y` is continuous and injective into a compact Hausdorff space, then
there is a continuous `h : Y → [0, 1]` with `∫ h(π x) a(x) dμ(x) > 0`.

Choose a compact neighbourhood `V` of `x₀` on which `a > c := a(x₀)/2`, and a continuous
compactly supported `b` with `∫ |a - b| ≤ c μ(V)/2`. Urysohn's lemma on `Y` gives `h = 1` on
`π(V)` and `h = 0` on `π(supp b ∩ {a ≤ c})`; these compact sets are disjoint because `π` is
injective. Pointwise `h(π x) a(x) ≥ c 1_V(x) - |a(x) - b(x)|`. -/
theorem exists_integral_comp_mul_pos {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormalSpace X] [T2Space X] [LocallyCompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {μ : Measure X} [μ.Regular] [μ.IsOpenPosMeasure]
    {π : X → Y} (hπ : Continuous π) (hinj : Function.Injective π) {a : X → ℝ}
    (ha : Continuous a) (hai : Integrable a μ) {x₀ : X} (hx₀ : 0 < a x₀) :
    ∃ h : C(Y, ℝ), (∀ y, h y ∈ Icc (0 : ℝ) 1) ∧ 0 < ∫ x, h (π x) * a x ∂μ := by
  set c : ℝ := a x₀ / 2 with hc
  have hc0 : 0 < c := by positivity
  set U : Set X := {x | c < a x} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const ha
  have hx₀U : x₀ ∈ U := by
    change c < a x₀
    linarith
  obtain ⟨V, hVc, hx₀V, hVU⟩ := exists_compact_subset hUo hx₀U
  have hμV : 0 < μ V := μ.measure_pos_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx₀V)
  have hμV' : μ V < ⊤ := hVc.measure_lt_top
  set m : ℝ := (μ V).toReal with hm
  have hm0 : 0 < m := ENNReal.toReal_pos hμV.ne' hμV'.ne
  have hε : 0 < c * m / 2 := by positivity
  obtain ⟨b, hbs, hbint, -, hbi⟩ := hai.exists_hasCompactSupport_integral_sub_le hε
  set D : Set X := tsupport b \ U with hD
  have hDc : IsCompact D := hbs.isCompact.diff hUo
  have hdisj : Disjoint (π '' D) (π '' V) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨d, hd, rfl⟩ ⟨v, hv, hvd⟩
    have : v = d := hinj hvd
    subst this
    exact hd.2 (hVU hv)
  obtain ⟨h, h0, h1, hI⟩ := exists_continuous_zero_one_of_isClosed
    (hDc.image hπ).isClosed (hVc.image hπ).isClosed hdisj
  refine ⟨h, hI, ?_⟩
  have hhm : AEStronglyMeasurable (fun x => h (π x)) μ :=
    (h.continuous.comp hπ).aestronglyMeasurable
  have hint : Integrable (fun x => h (π x) * a x) μ :=
    hai.bdd_mul hhm (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hI _).1]
      exact (hI _).2)
  have hdiff : Integrable (fun x => ‖a x - b x‖) μ := (hai.sub hbi).norm
  have hind : Integrable (V.indicator fun _ => c) μ :=
    (integrableOn_const hμV'.ne).integrable_indicator hVc.measurableSet
  have hle : ∀ x, V.indicator (fun _ => c) x - ‖a x - b x‖ ≤ h (π x) * a x := by
    intro x
    by_cases hxV : x ∈ V
    · rw [indicator_of_mem hxV, h1 (mem_image_of_mem π hxV), Pi.one_apply, one_mul]
      have := hVU hxV
      change c < a x at this
      linarith [norm_nonneg (a x - b x)]
    · rw [indicator_of_notMem hxV, zero_sub]
      by_cases hxU : x ∈ U
      · change c < a x at hxU
        have : 0 ≤ h (π x) * a x := mul_nonneg (hI _).1 (by linarith)
        linarith [norm_nonneg (a x - b x)]
      · by_cases hxb : x ∈ tsupport b
        · rw [h0 (mem_image_of_mem π ⟨hxb, hxU⟩), Pi.zero_apply, zero_mul]
          linarith [norm_nonneg (a x - b x)]
        · have hb0 : b x = 0 := image_eq_zero_of_notMem_tsupport hxb
          rw [hb0, sub_zero, Real.norm_eq_abs]
          have habs : |h (π x) * a x| ≤ |a x| := by
            rw [abs_mul, abs_of_nonneg (hI _).1]
            exact mul_le_of_le_one_left (abs_nonneg _) (hI _).2
          linarith [neg_abs_le (h (π x) * a x)]
  have hmono : ∫ x, (V.indicator (fun _ => c) x - ‖a x - b x‖) ∂μ ≤
      ∫ x, h (π x) * a x ∂μ :=
    integral_mono (hind.sub hdiff) hint hle
  rw [integral_sub hind hdiff, integral_indicator_const _ hVc.measurableSet] at hmono
  have hreal : (μ V).toReal • c = c * m := by
    rw [smul_eq_mul, mul_comm]
  rw [measureReal_def, hreal] at hmono
  linarith

end Langlands.RealReductive.TemperedOpposite
