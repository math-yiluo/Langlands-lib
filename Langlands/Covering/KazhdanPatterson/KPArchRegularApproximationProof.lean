import Langlands.Covering.KazhdanPatterson.KPArchRegularApproximationStatement
import Langlands.Covering.KazhdanPatterson.KPArchRegularSmoothProof
import Langlands.Covering.KazhdanPatterson.KPArchRegularConullProof
import Langlands.BaseChange.WeylDiscriminantTopology

/-! # A conjugation invariant regularization of covering tests at infinity -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Analysis KPArchRadial JacquetLanglands
open BaseChange KTheory NumberField _root_.MeasureTheory Filter
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical Real _root_.Topology Manifold ContDiff Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction
open private rootWeyl_smooth rootWeyl_ne_zero from
  Langlands.Covering.KazhdanPatterson.KPArchRegularSmoothProof

variable {K : Type} [Field K] [NumberField K]
local notation "V" => NumberField.InfinitePlace K
local notation "G" => InfiniteAdelicGL K 2
local notation "e" => archimedeanGLCoordinates K 2
local notation "A" => ArchimedeanMatrix K 2
local notation "U" => ArchimedeanGL K 2
local notation "I" => 𝓘(ℝ, A)
local notation "R" => fun g : G => ∀ v, IsRegularSemisimple (infiniteCoordinates K 2 g v)
local notation "χ" => kpArchRegularCutoff (K := K)

private theorem rootWeyl_continuous : Continuous (kpArchRootWeyl (K := K)) := by
  unfold kpArchRootWeyl
  refine continuous_finsetProd _ fun v _ => ?_
  have hj : Continuous (fun g : G => infiniteCoordinates K 2 g v) :=
    (continuous_apply v).comp (infiniteCoordinates K 2).continuous
  have hd : Continuous (fun g : G => (weylDiscriminant (infiniteCoordinates K 2 g v) : v.Completion)) :=
    (continuous_weylDiscriminant (F := v.Completion) (n := 2)).comp hj
  exact Complex.continuous_ofReal.comp (hd.norm.pow v.mult).sqrt

private theorem rootWeyl_zero (g : G) (hg : ¬ (R) g) : kpArchRootWeyl g = 0 := by
  by_contra hn
  apply hg
  intro v
  apply kpRegular_of_discriminant
  intro hz
  apply hn
  unfold kpArchRootWeyl
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  rw [hz, norm_zero, zero_pow NumberField.InfinitePlace.mult_ne_zero, Real.sqrt_zero,
    Complex.ofReal_zero]

private theorem rootWeyl_conj (g z : G) : kpArchRootWeyl (z * g * z⁻¹) = kpArchRootWeyl g := by
  unfold kpArchRootWeyl
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [map_mul, map_mul, map_inv, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply,
    weylDiscriminant_conj]

private theorem cutoff_bounds (m : ℕ) (g : G) : (χ) m g ∈ Set.Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem cutoff_eventually_one (g : G) (hg : (R) g) :
    ∀ᶠ m in atTop, (χ) m g = 1 := by
  have h := norm_pos_iff.mpr (rootWeyl_ne_zero g hg)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖kpArchRootWeyl g‖)
  filter_upwards [eventually_ge_atTop N] with m hm
  apply Real.smoothTransition.one_of_one_le
  have ht := (div_lt_iff₀ h).mp (hN.trans_le (Nat.cast_le.mpr hm))
  linarith

private theorem cutoff_zero_near (m : ℕ) (g : G) (hg : ¬ (R) g) :
    ∀ᶠ y in 𝓝 g, (χ) m y = 0 := by
  have hd : Continuous (fun y : G => (m : ℝ) * ‖kpArchRootWeyl y‖) :=
    continuous_const.mul rootWeyl_continuous.norm
  have h : (m : ℝ) * ‖kpArchRootWeyl g‖ < 1 := by simp [rootWeyl_zero g hg]
  filter_upwards [hd.continuousAt.eventually_lt continuousAt_const h] with y hy
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le)

private theorem cutoff_smooth (m : ℕ) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x : U => ((χ) m ((e).symm x) : ℂ)) := by
  intro x
  by_cases h : (R) ((e).symm x)
  · let f := fun z : ℂ => (Real.smoothTransition (m * ‖z‖ - 1) : ℂ)
    have hf : ContDiffAt ℝ ∞ f (kpArchRootWeyl ((e).symm x)) := by
      apply Complex.ofRealCLM.contDiff.contDiffAt.comp
      apply Real.smoothTransition.contDiffAt.comp
      exact (contDiffAt_const.mul (contDiffAt_norm ℂ (rootWeyl_ne_zero _ h))).sub contDiffAt_const
    exact hf.comp_contMDiffAt (f := kpArchRootWeyl ∘ (e).symm) (x := x) (rootWeyl_smooth x h)
  · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [((e).symm.continuous.tendsto x).eventually (cutoff_zero_near m _ h)] with y hy
    change (χ) m ((e).symm y) = 0 at hy
    rw [hy, Complex.ofReal_zero]

local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
  constructor
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hf : ContDiff ℝ ∞ (Prod.fst : ℂ × ℂ → ℂ) := contDiff_fst
  exact (hf.mul contDiff_snd).contMDiff

section Tests

variable {H : Type} [TopologicalSpace H] [ChartedSpace (ArchimedeanMatrix K 2) H]
    (p : H → InfiniteAdelicGL K 2)
    (hp : ContMDiff 𝓘(ℝ, ArchimedeanMatrix K 2) 𝓘(ℝ, ArchimedeanMatrix K 2) ∞
      (archimedeanGLCoordinates K 2 ∘ p))
    (b : ManifoldTestFunction 𝓘(ℝ, ArchimedeanMatrix K 2) H)

include hp in
private theorem cutoff_test (m : ℕ) :
    ∃ d : ManifoldTestFunction I H, (∀ x, d.val x = ((χ) m (p x) : ℂ) * b.val x) ∧
      tsupport d.val ⊆ tsupport b.val ∧ ∀ x ∈ tsupport d.val, (R) (p x) := by
  let f := fun x => ((χ) m (p x) : ℂ)
  have hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f := by
    simpa only [Function.comp_def, ContinuousMulEquiv.symm_apply_apply] using
      (cutoff_smooth m).comp hp
  have hc : Continuous p := by
    simpa only [Function.comp_def, ContinuousMulEquiv.symm_apply_apply] using
      (show Continuous (e).symm from (e).symm.continuous).comp hp.continuous
  have hd : f * b.val ∈ manifoldTestFunctions I H :=
    ⟨hf.mul b.contMDiff, b.hasCompactSupport.mul_left⟩
  refine ⟨⟨_, hd⟩, fun _ => rfl, tsupport_mul_subset_right, ?_⟩
  intro x hx
  by_contra h
  apply ((notMem_tsupport_iff_eventuallyEq (f := f) (x := x)).mpr ?_) (tsupport_mul_subset_left hx)
  filter_upwards [(hc.tendsto x).eventually (cutoff_zero_near m _ h)] with y hy
  change ((χ) m (p y) : ℂ) = 0
  rw [hy, Complex.ofReal_zero]

private theorem cutoff_pairing [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) (hr : ∀ᵐ x ∂μ, (R) (p x)) (d : ℕ → ManifoldTestFunction I H)
    (hd : ∀ m x, (d m).val x = ((χ) m (p x) : ℂ) * b.val x)
    (Θ : H → ℂ) (hΘ : LocallyIntegrable Θ μ) :
    Tendsto (fun m => ∫ x, (d m).val x * Θ x ∂μ) atTop (𝓝 (∫ x, b.val x * Θ x ∂μ)) := by
  have hi (a : ManifoldTestFunction I H) : Integrable (fun x => a.val x * Θ x) μ :=
    hΘ.integrable_smul_left_of_hasCompactSupport a.contMDiff.continuous a.hasCompactSupport
  refine tendsto_integral_of_dominated_convergence (fun x => ‖b.val x * Θ x‖)
    (fun m => (hi (d m)).aestronglyMeasurable) (hi b).norm ?_ ?_
  · intro m
    refine Eventually.of_forall fun x => ?_
    rw [hd, mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (cutoff_bounds m (p x)).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_bounds m (p x)).2
  · filter_upwards [hr] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_eventually_one _ hx] with m hm
    rw [hd, hm, Complex.ofReal_one, one_mul]

end Tests

/-- Conjugation invariant cutoffs preserve the central transformation law,
give smooth kernels on both groups and converge against each locally
integrable covering density. -/
theorem kpArchRegularApproximation : KPArchRegularApproximationStatement := by
  intro K _ _ n _ hζ C
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  intro Γ p j e' I' reg c'
  constructor
  · intro g
    refine ⟨fun m => cutoff_bounds m g, ?_, ?_, cutoff_eventually_one g⟩
    · intro m l hml
      exact Real.smoothTransition.monotone
        (sub_le_sub (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hml) (norm_nonneg _)) le_rfl)
    · intro m z
      change kpArchRegularCutoff m (z * g * z⁻¹) = kpArchRegularCutoff m g
      unfold kpArchRegularCutoff
      rw [rootWeyl_conj]
  obtain ⟨h, hLie, -, htest⟩ := kpArchRegularSmooth K n hζ C
  refine ⟨h, hLie, ?_⟩
  let : ChartedSpace (ArchimedeanMatrix K 2) Γ := h.liftedChartedSpace
  have hp : ContMDiff I' I' ∞ (e' ∘ p) := h.contMDiff_liftedChartedSpace I'
  have hj (a : rootsOfUnity n K) : p (j a) = 1 := by
    change AdelicGL.infinite K 2 (kpNumberFieldAdelicProjection C.datum (inl C.datum.cocycle a)) = 1
    rw [kpNumberFieldAdelicProjection_inl, map_one]
  intro b hb
  choose d hd hs hr using cutoff_test p hp b
  choose u hu using fun m => htest (d m).val (d m).contMDiff (d m).hasCompactSupport (hr m)
  refine ⟨d, u, ?_, ?_⟩
  · intro m
    refine ⟨hd m, ?_, hs m, hr m, hu m, ?_⟩
    · intro a x
      rw [hd, hd, hb, map_mul, hj, one_mul, mul_left_comm]
    · intro g
      have hpow : p (kpArchCorrectedPower C g) = g ^ n :=
        (kpArchRegularLift K n hζ C b.val b.contMDiff.continuous b.hasCompactSupport).1 g
      rw [hu, kpArchRegularPullback, hd, hpow, kpArchRegularPullback, mul_left_comm]
  · intro _ _ μ _ Θ hΘ
    have : T2Space Γ := (kpPureArchimedeanCover K n 2 _ C.datum C.levels C.proj).2.1
    exact cutoff_pairing p b μ ((kpArchRegularConull K n hζ C).2 μ) d hd Θ hΘ

end Langlands.KazhdanPatterson
