import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic
import Langlands.Analysis.SeveralComplex.ParametricHolomorphy
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Local division by the coordinate equations of an analytic graph -/

noncomputable section

open Filter Metric Set MeasureTheory
open scoped Topology Interval

namespace Langlands.Analysis.SeveralComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {κ : Type*} [Fintype κ]

private theorem exists_vertical_difference_factors {g : E × (κ → ℂ) → ℂ} {x : E}
    (hg : AnalyticAt ℂ g (x, 0)) :
    ∃ c : κ → E × (κ → ℂ) → ℂ, (∀ j, AnalyticAt ℂ (c j) (x, 0)) ∧
      (fun z => g z - g (z.1, 0)) =ᶠ[𝓝 (x, 0)] fun z => ∑ j, z.2 j * c j z := by
  classical
  let Z := E × (κ → ℂ)
  obtain ⟨r, hr, hgr⟩ := hg.exists_ball_analyticOnNhd
  let W : Set Z := ball (x, 0) r
  let clip (t : ℝ) := max 0 (min 1 t)
  have hclip (t : ℝ) : clip t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  let p (z : Z) (t : ℝ) : Z := (z.1, (clip t : ℂ) • z.2)
  have hp (z : Z) (hz : z ∈ W) (t : ℝ) : p z t ∈ W := by
    change dist z (x, 0) < r at hz
    change dist (p z t) (x, 0) < r
    rw [Prod.dist_eq, max_lt_iff] at hz ⊢
    refine ⟨hz.1, ?_⟩
    change dist ((clip t : ℂ) • z.2) 0 < r
    rw [dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hclip t).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hclip t).2).trans_lt
      (by simpa only [dist_zero_right] using hz.2)
  let D (z : Z) (t : ℝ) : Z →L[ℂ] ℂ := fderiv ℂ g (p z t)
  have hc : ContinuousOn (Function.uncurry D) (W ×ˢ univ) := by
    apply (hgr.fderiv.continuousOn).comp _ (fun z hz => hp z.1 hz.1 z.2)
    exact ((continuous_fst.comp continuous_fst).prodMk
      ((Complex.continuous_ofReal.comp (hcclip.comp continuous_snd)).smul
        (continuous_snd.comp continuous_fst))).continuousOn
  have hd (t : ℝ) : DifferentiableOn ℂ (fun z => D z t) W := by
    apply hgr.fderiv.differentiableOn.comp _ (fun z hz => hp z hz t)
    have hfst : Differentiable ℂ (fun z : Z => z.1) := differentiable_fst
    have hsnd : Differentiable ℂ (fun z : Z => z.2) := differentiable_snd
    exact (hfst.prodMk (hsnd.const_smul (clip t : ℂ))).differentiableOn
  let Q (z : Z) : Z →L[ℂ] ℂ := ∫ t : ℝ in 0..1, D z t
  have hQ : AnalyticAt ℂ Q (x, 0) :=
    analyticAt_of_differentiableOn isOpen_ball
      (differentiableOn_intervalIntegral_of_continuousOn isOpen_ball hc hd 0 1) (mem_ball_self hr)
  let e (j : κ) : Z := (0, Pi.single j 1)
  refine ⟨fun j z => Q z (e j),
    fun j => ((ContinuousLinearMap.apply ℂ ℂ (e j)).analyticAt (Q (x, 0))).comp hQ, ?_⟩
  filter_upwards [ball_mem_nhds (x, 0) hr] with z hz
  have hcz : Continuous (D z) :=
    hc.comp_continuous (continuous_const.prodMk continuous_id) fun t => ⟨hz, trivial⟩
  have hi : IntervalIntegrable (D z) volume 0 1 := hcz.intervalIntegrable _ _
  have hDeriv (t : ℝ) (ht : t ∈ [[(0 : ℝ), 1]]) :
      HasDerivAt (fun s : ℝ => g (z.1, (s : ℂ) • z.2)) (D z t (0, z.2)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have ht' : clip t = t := by simp [clip, ht.1, ht.2]
    have hpath : HasDerivAt (fun s : ℂ => (z.1, s • z.2)) ((0 : E), z.2) (t : ℂ) := by
      simpa only [one_smul] using (hasDerivAt_const (t : ℂ) z.1).prodMk
        ((hasDerivAt_id' (x := (t : ℂ))).smul_const z.2)
    have ha := (hgr (p z t) (hp z hz t)).differentiableAt.hasFDerivAt
    have ha' : HasFDerivAt g (D z t) (z.1, (t : ℂ) • z.2) := by
      simpa only [D, p, ht'] using ha
    exact (ha'.comp_hasDerivAt (t : ℂ) hpath).comp_ofReal
  have hFTC : Q z (0, z.2) = g z - g (z.1, 0) := by
    rw [show Q z (0, z.2) = ∫ t : ℝ in 0..1, D z t (0, z.2) from
      ContinuousLinearMap.intervalIntegral_apply hi _]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
      (((ContinuousLinearMap.apply ℂ ℂ ((0 : E), z.2)).continuous.comp hcz).intervalIntegrable _ _)
    simpa only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul] using h
  have he : ∑ j, z.2 j • e j = (0, z.2) := by
    apply Prod.ext
    · change (AddMonoidHom.fst E (κ → ℂ)) (∑ j, z.2 j • e j) = 0
      rw [map_sum]
      change (∑ j, z.2 j • (0 : E)) = 0
      simp
    · change (AddMonoidHom.snd E (κ → ℂ)) (∑ j, z.2 j • e j) = z.2
      rw [map_sum]
      convert Finset.univ_sum_single z.2 using 1
      apply Finset.sum_congr rfl
      intro j _
      ext k
      change z.2 j * Pi.single (M := fun _ : κ => ℂ) j 1 k =
        Pi.single (M := fun _ : κ => ℂ) j (z.2 j) k
      by_cases hj : k = j <;> simp [hj]
  rw [← hFTC, ← he, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Near a point of an analytic graph, the difference between a function and
its restriction extended by projection is a sum of the vertical coordinate
differences with analytic coefficients. -/
theorem exists_analytic_graph_difference_factors {g : E × (κ → ℂ) → ℂ}
    {f : E → κ → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (x, f x)) :
    ∃ c : κ → E × (κ → ℂ) → ℂ, (∀ j, AnalyticAt ℂ (c j) (x, f x)) ∧
      (fun z => g z - g (z.1, f z.1)) =ᶠ[𝓝 (x, f x)]
        fun z => ∑ j, (z.2 j - f z.1 j) * c j z := by
  let plus (z : E × (κ → ℂ)) := (z.1, z.2 + f z.1)
  let minus (z : E × (κ → ℂ)) := (z.1, z.2 - f z.1)
  have hfst (z : E × (κ → ℂ)) : AnalyticAt ℂ (fun z : E × (κ → ℂ) => z.1) z :=
    (ContinuousLinearMap.fst ℂ E (κ → ℂ)).analyticAt z
  have hsnd (z : E × (κ → ℂ)) : AnalyticAt ℂ (fun z : E × (κ → ℂ) => z.2) z :=
    (ContinuousLinearMap.snd ℂ E (κ → ℂ)).analyticAt z
  have hplus : AnalyticAt ℂ plus (x, 0) :=
    (hfst (x, 0)).prod ((hsnd (x, 0)).add (hf.comp (hfst (x, 0))))
  have hminus : AnalyticAt ℂ minus (x, f x) :=
    (hfst (x, f x)).prod ((hsnd (x, f x)).sub (hf.comp (hfst (x, f x))))
  have hplusx : plus (x, 0) = (x, f x) := by simp [plus]
  have hminusx : minus (x, f x) = (x, 0) := by simp [minus]
  obtain ⟨d, hd, he⟩ := exists_vertical_difference_factors ((hplusx.symm ▸ hg).comp hplus)
  refine ⟨fun j => d j ∘ minus, fun j => (hminusx.symm ▸ hd j).comp hminus, ?_⟩
  have ht := hminus.continuousAt.tendsto
  rw [hminusx] at ht
  filter_upwards [ht.eventually he] with z hz
  simpa only [Function.comp_apply, plus, minus, sub_add_cancel, zero_add, Pi.sub_apply] using hz

end Langlands.Analysis.SeveralComplex
