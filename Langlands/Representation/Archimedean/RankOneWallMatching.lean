import Langlands.Representation.Archimedean.RankOneWallAverage
import Langlands.HarmonicAnalysis.Distribution.ProductFiberIntegral

/-! # Pointwise matching of normal derivatives on a rank-one wall -/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ContDiff Distributions Topology
open Langlands.Analysis Langlands.HarmonicAnalysis

namespace Langlands.Archimedean

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {U : Opens Z} {V : Opens ℝ}

local notation "W" => productTestDomain U V
local notation "Tests" => 𝓓(W, ℝ)
local notation "R" => rankOneRadialTransposeTest

variable [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [IsLocallyFiniteMeasure μ]

/-- The derivative in the second coordinate at the wall. -/
def rankOneWallDerivative (F : Z × ℝ → ℂ) (z : Z) := deriv (fun t => F (z,t)) 0

omit [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] in
theorem continuous_rankOneWallDerivative {F : Z × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) :
    Continuous (rankOneWallDerivative F) := by
  have he : rankOneWallDerivative F = fun z => fderiv ℝ F (z,0) (0,1) := by
    funext z
    have h : HasDerivAt (fun t : ℝ => (z,t)) (0,1) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h).deriv
  rw [he]
  exact ((hF.continuous_fderiv (by simp)).comp
    (continuous_id.prodMk continuous_const)).clm_apply continuous_const

omit [FiniteDimensional ℝ Z] in
private theorem smooth_average {F : Z × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (a : 𝓓(U, ℝ))
    (x : ℝ) :
    ContDiffAt ℝ ∞ (fun t => rankOneWallAverage μ F a t) x ∧
    deriv (rankOneWallAverage μ F a) x = ∫ z, a z • deriv (fun t => F (z,t)) x ∂μ := by
  let b : ContDiffBump x := ⟨1/2, 1, by norm_num, by norm_num⟩
  let g (p : ℝ × Z) := b p.1 • (a p.2 • F p.swap)
  have hs : tsupport g ⊆ tsupport b ×ˢ tsupport a := by
    refine closure_minimal ?_ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro p hp
    exact ⟨subset_tsupport b fun h => hp (by simp [g, h]),
      subset_tsupport a fun h => hp (by simp [g, h])⟩
  let f : 𝓓(productTestDomain (⊤ : Opens ℝ) U, ℂ) :=
    ⟨g, (b.contDiff.comp contDiff_fst).smul
      ((a.contDiff.comp contDiff_snd).smul (hF.comp (contDiff_snd.prodMk contDiff_fst))),
      (b.hasCompactSupport.prod a.hasCompactSupport).of_isClosed_subset (isClosed_tsupport _) hs,
      fun _ h => ⟨trivial, a.tsupport_subset (hs h).2⟩⟩
  have hg (z : Z) : (fun t => f (t,z)) =ᶠ[𝓝 x] fun t => a z • F (z,t) := by
    filter_upwards [b.eventuallyEq_one] with t ht
    change b t • (a z • F (z,t)) = _
    rw [show b t = 1 from ht, one_smul]
  have he : rankOneWallAverage μ F a =ᶠ[𝓝 x] productFiberIntegralTest μ f := by
    filter_upwards [b.eventuallyEq_one] with t ht
    change (∫ z, (a z : ℂ) * F (z,t) ∂μ) = ∫ z, b t • (a z • F (z,t)) ∂μ
    simp only [show b t = 1 from ht, one_smul, Complex.real_smul]
  refine ⟨(productFiberIntegralTest μ f).contDiff.contDiffAt.congr_of_eventuallyEq he, ?_⟩
  have hd := iteratedFDeriv_productFiberIntegralTest_apply μ f 1 x (fun _ => 1)
  simp only [iteratedFDeriv_one_apply, fderiv_apply_one_eq_deriv] at hd
  rw [he.deriv_eq, hd]
  apply integral_congr_ae
  filter_upwards with z
  have hz : Differentiable ℝ (fun t => F (z,t)) :=
    (hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  rw [(hg z).deriv_eq]
  exact ((hz x).hasDerivAt.const_smul (a z)).deriv

private theorem match_of_averages [μ.IsOpenPosMeasure]
    {P N : Z × ℝ → ℂ} (hp : ContDiff ℝ ∞ P) (hn : ContDiff ℝ ∞ N)
    (he : ∀ a : 𝓓(U, ℝ), deriv (rankOneWallAverage μ P a) 0 =
      deriv (rankOneWallAverage μ N a) 0) :
    EqOn (rankOneWallDerivative P) (rankOneWallDerivative N) U := by
  have cp := continuous_rankOneWallDerivative hp
  have cn := continuous_rankOneWallDerivative hn
  have ip := cp.locallyIntegrable.locallyIntegrableOn (μ := μ) (U : Set Z)
  have inn := cn.locallyIntegrable.locallyIntegrableOn (μ := μ) (U : Set Z)
  apply Measure.eqOn_open_of_ae_eq (μ := μ) _ U.isOpen cp.continuousOn cn.continuousOn
  apply Distribution.ofFun_injective (Ω := U) (n := ⊤) ip inn
  ext a
  rw [Distribution.ofFun_apply ip, Distribution.ofFun_apply inn]
  exact (smooth_average μ hp a 0).2.symm.trans ((he a).trans (smooth_average μ hn a 0).2)

variable (C : LinearMap.BilinForm ℝ Z) (hC : C.Nondegenerate)
local notation "B" => rankOneCentralLaplacianTest C hC
local notation "L" => bilinFormLaplacianTestCLM C hC (Module.finBasis ℝ Z)
local notation "A" => rankOneWallAverage μ

/-- A smooth formula for the normalized density in a signed square-root coordinate. -/
def HasRankOneWallFormula (D : Opens Z) (θ F : Z × ℝ → ℂ) (s d : ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ ∀ t ∈ Ioo 0 d, ∀ z ∈ D, (t : ℂ) * θ (z, s * t ^ 2) = F (z,t)

variable {θ : Z × ℝ → ℂ} {d : ℝ}

omit [FiniteDimensional ℝ Z] [BorelSpace Z] [IsLocallyFiniteMeasure μ] in
private theorem average_formula {F : Z × ℝ → ℂ} {s : ℝ} (hf : HasRankOneWallFormula U θ F s d)
    (a : 𝓓(U, ℝ)) {t : ℝ} (ht : t ∈ Ioo 0 d) :
    (t : ℂ) * A θ a (s * t ^ 2) = A F a t := by
  rw [rankOneWallAverage, rankOneWallAverage, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ U
  · rw [← hf.2 t ht z hz, mul_left_comm]
  · simp [show a z = 0 from a.zero_on_compl hz]

private theorem average_source_formula {F : Z × ℝ → ℂ} {s : ℝ}
    (hf : HasRankOneWallFormula U θ F s d) (k : ℝ) (ev : ℂ) (a : 𝓓(U, ℝ)) :
    ∃ H : ℝ → ℂ, Continuous H ∧ ∀ t ∈ Ioo 0 d,
      (t : ℂ) * rankOneWallSource C hC μ θ k ev a (s * t ^ 2) = H t := by
  have hc (b : 𝓓(U, ℝ)) : Continuous (A F b) :=
    (contDiff_iff_contDiffAt.mpr (fun x => (smooth_average μ hf.1 b x).1)).continuous
  refine ⟨fun t => (k : ℂ)⁻¹ * (ev * A F a t - A F (L a) t),
    continuous_const.mul ((continuous_const.mul (hc a)).sub (hc (L a))), ?_⟩
  intro t ht
  dsimp only
  rw [rankOneWallSource, ← average_formula μ hf a ht, ← average_formula μ hf (L a) ht]
  ring

/-- Smooth formulas for the normalized densities match to first derivative
on the entire wall patch. Only the distributional equation is required. -/
theorem rankOneWallDerivative_eqOn [μ.IsOpenPosMeasure]
    {k : ℝ} (hk : k ≠ 0) (ev : ℂ) (S : 𝓓'(W, ℂ))
    (hθ : LocallyIntegrableOn θ W (μ.prod volume))
    (hs : ∀ f : Tests, tsupport f ⊆ {x : Z × ℝ | x.2 ≠ 0} →
      S f = Distribution.ofFun W θ (μ.prod volume) ⊤ f)
    (hS : ∀ f : Tests, S (k • R f + B f) = ev * S f)
    (hV : (0 : ℝ) ∈ V) (hd : 0 < d) {P N : Z × ℝ → ℂ}
    (hp : HasRankOneWallFormula U θ P 1 d) (hn : HasRankOneWallFormula U θ N (-1) d) :
    EqOn (rankOneWallDerivative P) (rankOneWallDerivative N) U := by
  apply match_of_averages μ hp.1 hn.1
  intro a
  obtain ⟨Hp, cp, hsp⟩ := average_source_formula μ C hC hp k ev a
  obtain ⟨Hn, cn, hsn⟩ := average_source_formula μ C hC hn k ev a
  have hg (F : Z × ℝ → ℂ) (hf : ContDiff ℝ ∞ F) : ContDiff ℝ 2 (A F a) :=
    (contDiff_iff_contDiffAt.mpr (fun x => (smooth_average μ hf a x).1)).of_le (by simp)
  refine deriv_eq_of_rankOneRadialWeak hd (A θ a) (rankOneWallSource C hC μ θ k ev a)
    _ _ Hp Hn (hg _ hp.1) (hg _ hn.1) cp cn
    (fun t ht => by simpa only [one_mul] using average_formula μ hp a ht)
    (fun t ht => by simpa only [neg_one_mul] using average_formula μ hn a ht)
    (by simpa only [one_mul] using hsp) (by simpa only [neg_one_mul] using hsn) ?_
  intro r hr'
  have hr := hr'.1
  have hI : Ioo (-(r ^ 2)) (r ^ 2) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by simpa using sq_pos_of_pos hr) (sq_pos_of_pos hr)
  obtain ⟨b, hb, hK, hbD, hbd, hb0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (inter_mem (V.isOpen.mem_nhds hV) hI)
  let φ : 𝓓(V, ℝ) := ⟨b, hbD, hK, hb.trans inter_subset_left⟩
  let ψ := fun q => (φ q : ℂ)
  have hψ : ContDiff ℝ 2 ψ := Complex.ofRealCLM.contDiff.comp (φ.contDiff.of_le (by simp))
  have ht : tsupport ψ ⊆ Ioo (-(r ^ 2)) (r ^ 2) := by
    refine Subset.trans ?_ (hb.trans inter_subset_right)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    exact subset_tsupport b (fun h => hx (by change (b x : ℂ) = 0; simp [h]))
  have hz (x : ℝ) (hx : x ∉ Ioo (-(r ^ 2)) (r ^ 2)) :
      ψ x = 0 ∧ deriv ψ x = 0 ∧ deriv (deriv ψ) x = 0 := by
    have ho : x ∉ tsupport ψ := mt (@ht x) hx
    exact ⟨image_eq_zero_of_notMem_tsupport ho,
      image_eq_zero_of_notMem_tsupport (fun h => ho (tsupport_deriv_subset h)),
      image_eq_zero_of_notMem_tsupport (fun h => ho (tsupport_deriv_subset (tsupport_deriv_subset h)))⟩
  have h₁ := hz (r ^ 2) (by simp)
  have h₂ := hz (-(r ^ 2)) (by simp)
  obtain ⟨hi, hw⟩ := rankOneWallAverage_equation C hC μ θ hk ev S hθ hs hS a φ
  refine ⟨ψ, hψ, ?_, ?_, h₁.1, h₂.1, h₁.2.1, h₂.2.1, hi.intervalIntegrable, ?_⟩
  · intro q
    have hbq := hbd (mem_range_self q)
    change ‖(b q : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg hbq.1]
    exact hbq.2
  · change (b 0 : ℂ) = 1
    simp [hb0]
  refine (intervalIntegral.integral_eq_integral_of_support_subset ?_).trans hw
  intro x hx
  by_contra he
  obtain ⟨h, h', h''⟩ := hz x (fun h => he (Ioo_subset_Ioc_self h))
  exact hx (by simp [rankOneRadialTranspose, h, h', h''])

end Langlands.Archimedean
