import Langlands.Cohomology.ArtinComparison.ComplexAffineOpenNormalForm
import Langlands.Analysis.SeveralComplex.ParametricHolomorphy
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic

/-! # Circle integrals in one coordinate of an affine open are holomorphic

Let `W` be an affine open of a complex scheme `X` with polynomial coordinates `c` as in
`Langlands.Cohomology.ArtinComparison.ComplexAffineOpenNormalForm`, and suppose that the complex
points of `W` carry a substitution `subst x ζ` that replaces the coordinate `c κ` by `ζ` and keeps
the others. Then the Cauchy-type integral `x ↦ ∮_{|ζ| = R} f (subst x ζ) / (ζ - c x κ) dζ` along
the circle `|ζ| = R` in that coordinate is holomorphic at a point `x₀ ∈ W(ℂ)` whenever `R > 0`,
`‖c x₀ κ‖ ≠ R` (the point is off the contour), and `f` is holomorphic at the sampled points
`subst x₀ ζ`, `|ζ| = R`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology Metric Set MeasureTheory
open scoped Real

namespace Langlands.Cohomology.ArtinComparison

theorem dist_update_update_lt {ι : Type} [Fintype ι] [DecidableEq ι] {v w : ι → ℂ} {κ : ι}
    {a b : ℂ} {r : ℝ} (hvw : dist v w < r) (hab : dist a b < r) :
    dist (Function.update v κ a) (Function.update w κ b) < r := by
  have hr : 0 < r := dist_nonneg.trans_lt hab
  refine (dist_pi_lt_iff hr).2 fun j => ?_
  by_cases hj : j = κ
  · subst hj
    simpa using hab
  · simp only [Function.update_of_ne hj]
    exact (dist_le_pi_dist v w j).trans_lt hvw

theorem differentiableAt_update_left {ι : Type} [Fintype ι] [DecidableEq ι] (κ : ι) (ζ : ℂ)
    (v : ι → ℂ) : DifferentiableAt ℂ (fun w : ι → ℂ => Function.update w κ ζ) v := by
  refine differentiableAt_pi.2 fun j => ?_
  by_cases hj : j = κ
  · subst hj
    simp only [Function.update_self]
    exact differentiableAt_const _
  · simp only [Function.update_of_ne hj]
    exact differentiableAt_apply j v

variable {X : Over (Spec (.of ℂ))} {W : X.left.Opens} {ι : Type} [Fintype ι] [DecidableEq ι]
  {c : complexPoints X → ι → ℂ}

/-- **Holomorphy of circle integrals in a coordinate.** Let `c` be polynomial coordinates on the
affine open `W` and, for `x ∈ W(ℂ)`, `subst x ζ` a point of `W` whose coordinates are those of
`x` with `c κ` replaced by `ζ`. If `x₀ ∈ W(ℂ)`, `R > 0`, `f` is holomorphic at the points
`subst x₀ ζ`, `|ζ| = R`, and `c x₀ κ` is off the circle (`‖c x₀ κ‖ ≠ R`), then
`x ↦ ∮_{|ζ| = R} f (subst x ζ) / (ζ - c x κ) dζ` is holomorphic at `x₀`. -/
theorem isComplexAnalyticAt_circleIntegral_coords (hW : IsAffineOpen W)
    (hpoly : ∀ g : Γ(X.left, W), ∃ P : MvPolynomial ι ℂ, ∀ x ∈ complexZariskiOpen X W,
      complexLocalValue X W g x = MvPolynomial.eval (c x) P)
    (hcoord : ∀ j, ∃ s : Γ(X.left, W), ∀ x ∈ complexZariskiOpen X W,
      c x j = complexLocalValue X W s x)
    (κ : ι) {subst : complexPoints X → ℂ → complexPoints X}
    (hsW : ∀ x ∈ complexZariskiOpen X W, ∀ ζ, subst x ζ ∈ complexZariskiOpen X W)
    (hsc : ∀ x ∈ complexZariskiOpen X W, ∀ ζ, c (subst x ζ) = Function.update (c x) κ ζ)
    {f : complexPoints X → ℂ} {x₀ : complexPoints X} (hx₀ : x₀ ∈ complexZariskiOpen X W)
    {R : ℝ} (hR : 0 < R) (hx₀R : ‖c x₀ κ‖ ≠ R)
    (hf : ∀ ζ ∈ sphere (0 : ℂ) R, IsComplexAnalyticAt f (subst x₀ ζ)) :
    IsComplexAnalyticAt (fun x => ∮ ζ in C(0, R), (ζ - c x κ)⁻¹ • f (subst x ζ)) x₀ := by
  -- local normal forms along the circle
  choose G ε hε hG hfG using fun s : ℝ => exists_analyticOnNhd_ball_coords hW hpoly
    (hsW x₀ hx₀ (circleMap 0 R s)) (hf _ (circleMap_mem_sphere 0 hR.le s))
  -- a Lebesgue number for the cover of `[0, 2π]` by the arcs where the normal forms apply
  obtain ⟨δ, hδ, hδU⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))
    (c := fun s => circleMap 0 R ⁻¹' ball (circleMap 0 R s) (ε s / 2))
    (fun s => isOpen_ball.preimage (continuous_circleMap 0 R))
    (fun θ _ => mem_iUnion.2 ⟨θ, mem_ball_self (half_pos (hε θ))⟩)
  choose! t ht using hδU
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * π / δ)
  have hNpos : (0 : ℝ) < N + 1 := by positivity
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 2 * π / (N + 1) := ⟨_, rfl⟩
  have hhpos : 0 < h := by rw [hh]; positivity
  have hNh : (N + 1) * h = 2 * π := by
    rw [hh]
    field_simp
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → ℝ, ∀ m, θ m = m * h := ⟨fun m => m * h, fun _ => rfl⟩
  have hθle : ∀ m, θ m ≤ θ (m + 1) := fun m => by
    rw [hθ, hθ]
    push_cast
    nlinarith
  have hθ0 : θ 0 = 0 := by simp [hθ]
  have hθN : θ (N + 1) = 2 * π := by
    rw [hθ]
    push_cast
    exact hNh
  -- the arcs and their centres
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ m, s m = t (θ m) := ⟨fun m => t (θ m), fun _ => rfl⟩
  obtain ⟨cl, hcl⟩ : ∃ cl : ℕ → ℝ → ℝ,
      ∀ m, cl m = fun τ => (projIcc (θ m) (θ (m + 1)) (hθle m) τ : ℝ) :=
    ⟨fun m τ => (projIcc (θ m) (θ (m + 1)) (hθle m) τ : ℝ), fun _ => rfl⟩
  have hcl_cont : ∀ m, Continuous (cl m) := fun m => by
    rw [hcl]
    exact continuous_subtype_val.comp continuous_projIcc
  have hcl_mem : ∀ m τ, cl m τ ∈ Icc (θ m) (θ (m + 1)) := fun m τ => by
    rw [hcl]
    exact (projIcc (θ m) (θ (m + 1)) (hθle m) τ).2
  have hcl_eq : ∀ m, ∀ τ ∈ Icc (θ m) (θ (m + 1)), cl m τ = τ := fun m τ hτ => by
    rw [hcl]
    simp only
    rw [projIcc_of_mem _ hτ]
  have hclose : ∀ m ∈ Finset.range (N + 1), ∀ τ,
      dist (circleMap 0 R (cl m τ)) (circleMap 0 R (s m)) < ε (s m) / 2 := by
    intro m hm τ
    have hmN : (m : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have hθm : θ m ∈ Icc 0 (2 * π) := by
      refine ⟨by rw [hθ]; positivity, ?_⟩
      rw [← hNh, hθ]
      nlinarith
    have hmem := hcl_mem m τ
    have h1 : θ (m + 1) = θ m + h := by
      rw [hθ, hθ]
      push_cast
      ring
    have hd : cl m τ ∈ ball (θ m) δ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hmem.1, hmem.2]
    rw [hs]
    exact ht (θ m) hθm hd
  -- a ball of parameters on which every arc integrand is defined
  set δ₀ : ℝ := |‖c x₀ κ‖ - R| with hδ₀
  have hδ₀pos : 0 < δ₀ := abs_pos.2 (sub_ne_zero.2 hx₀R)
  have hev : ∀ᶠ v in 𝓝 (c x₀), dist v (c x₀) < δ₀ ∧
      ∀ m ∈ Finset.range (N + 1), dist v (c x₀) < ε (s m) / 2 :=
    (show ∀ᶠ v in 𝓝 (c x₀), dist v (c x₀) < δ₀ from ball_mem_nhds _ hδ₀pos).and
      ((Filter.eventually_all_finset _).2 fun m _ => ball_mem_nhds _ (half_pos (hε _)))
  obtain ⟨η, hη, hηP⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hne : ∀ v ∈ ball (c x₀) η, ∀ τ, circleMap 0 R τ - v κ ≠ 0 := by
    intro v hv τ h0
    have hvκ : v κ = circleMap 0 R τ := (sub_eq_zero.1 h0).symm
    have hn : ‖v κ‖ = R := by rw [hvκ, norm_circleMap_zero, abs_of_pos hR]
    have h1 : dist (v κ) (c x₀ κ) < δ₀ := (dist_le_pi_dist v (c x₀) κ).trans_lt (hηP v hv).1
    have h2 : |‖v κ‖ - ‖c x₀ κ‖| ≤ dist (v κ) (c x₀ κ) := by
      rw [dist_eq_norm]
      exact abs_norm_sub_norm_le _ _
    rw [hn, abs_sub_comm] at h2
    linarith
  have hball : ∀ v ∈ ball (c x₀) η, ∀ m ∈ Finset.range (N + 1), ∀ τ,
      Function.update v κ (circleMap 0 R (cl m τ)) ∈
        ball (c (subst x₀ (circleMap 0 R (s m)))) (ε (s m)) := by
    intro v hv m hm τ
    rw [mem_ball, hsc x₀ hx₀]
    exact dist_update_update_lt ((hηP v hv).2 m hm |>.trans (half_lt_self (hε _)))
      ((hclose m hm τ).trans (half_lt_self (hε _)))
  -- the arc integrands
  obtain ⟨K, hK⟩ : ∃ K : ℕ → (ι → ℂ) → ℝ → ℂ, ∀ m, K m = fun v τ =>
      (circleMap 0 R (cl m τ) * Complex.I) * ((circleMap 0 R (cl m τ) - v κ)⁻¹ *
        G (s m) (Function.update v κ (circleMap 0 R (cl m τ)))) := ⟨_, fun _ => rfl⟩
  have hKcont : ∀ m ∈ Finset.range (N + 1),
      ContinuousOn (Function.uncurry (K m)) (ball (c x₀) η ×ˢ univ) := by
    intro m hm
    have hζc : Continuous fun p : (ι → ℂ) × ℝ => circleMap 0 R (cl m p.2) :=
      (continuous_circleMap 0 R).comp ((hcl_cont m).comp continuous_snd)
    have hu : Function.uncurry (K m) = fun p : (ι → ℂ) × ℝ =>
        (circleMap 0 R (cl m p.2) * Complex.I) * ((circleMap 0 R (cl m p.2) - p.1 κ)⁻¹ *
          G (s m) (Function.update p.1 κ (circleMap 0 R (cl m p.2)))) := by
      rw [hK]
      rfl
    rw [hu]
    refine (hζc.mul continuous_const).continuousOn.mul (ContinuousOn.mul ?_ ?_)
    · exact (hζc.sub ((continuous_apply κ).comp continuous_fst)).continuousOn.inv₀
        fun p hp => hne p.1 hp.1 _
    · exact (hG (s m)).continuousOn.comp (continuous_fst.update κ hζc).continuousOn
        fun p hp => hball p.1 hp.1 m hm p.2
  have hKdiff : ∀ m ∈ Finset.range (N + 1), ∀ τ,
      DifferentiableOn ℂ (fun v => K m v τ) (ball (c x₀) η) := by
    intro m hm τ v hv
    rw [hK]
    refine DifferentiableAt.differentiableWithinAt ?_
    refine (differentiableAt_const _).mul (DifferentiableAt.mul ?_ ?_)
    · exact ((differentiableAt_const _).sub (differentiableAt_apply κ v)).inv (hne v hv _)
    · exact ((hG (s m)) _ (hball v hv m hm τ)).differentiableAt.comp v
        (differentiableAt_update_left κ _ v)
  obtain ⟨H, hH⟩ : ∃ H : (ι → ℂ) → ℂ, ∀ v,
      H v = ∑ m ∈ Finset.range (N + 1), ∫ τ in θ m..θ (m + 1), K m v τ := ⟨_, fun _ => rfl⟩
  have hHd : DifferentiableOn ℂ H (ball (c x₀) η) := by
    refine (DifferentiableOn.sum (u := Finset.range (N + 1))
      (A := fun m v => ∫ τ in θ m..θ (m + 1), K m v τ) fun m hm =>
        Langlands.Analysis.SeveralComplex.differentiableOn_intervalIntegral_of_continuousOn
          isOpen_ball (hKcont m hm) (hKdiff m hm) _ _).congr fun v _ => ?_
    rw [hH, Finset.sum_apply]
  have hHa : AnalyticAt ℂ H (c x₀) :=
    Langlands.Analysis.SeveralComplex.analyticAt_of_differentiableOn isOpen_ball hHd
      (mem_ball_self hη)
  refine (isComplexAnalyticAt_comp_coords hcoord hx₀ hHa).congr ?_
  -- the circle integral is the sum of the arc integrals near `x₀`
  filter_upwards [(complexZariskiOpen X W).isOpen.mem_nhds hx₀,
    (continuousAt_coords hcoord hx₀).preimage_mem_nhds (ball_mem_nhds _ hη)] with x hxW hcx
  have hcx' : c x ∈ ball (c x₀) η := hcx
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, ∀ τ, F τ = deriv (circleMap 0 R) τ •
      ((circleMap 0 R τ - c x κ)⁻¹ • f (subst x (circleMap 0 R τ))) := ⟨_, fun _ => rfl⟩
  have hEq : ∀ m ∈ Finset.range (N + 1), EqOn F (K m (c x)) (Icc (θ m) (θ (m + 1))) := by
    intro m hm τ hτ
    have hclτ : cl m τ = τ := hcl_eq m τ hτ
    have hd : dist (c (subst x (circleMap 0 R τ))) (c (subst x₀ (circleMap 0 R (s m)))) <
        ε (s m) := by
      rw [hsc x hxW, hsc x₀ hx₀]
      have := hclose m hm τ
      rw [hclτ] at this
      exact dist_update_update_lt ((hηP _ hcx').2 m hm |>.trans (half_lt_self (hε _)))
        (this.trans (half_lt_self (hε _)))
    rw [hF, hK]
    simp only [hclτ, deriv_circleMap, smul_eq_mul]
    rw [hfG (s m) _ (hsW x hxW _) hd, hsc x hxW]
  have hint : ∀ m < N + 1, IntervalIntegrable F volume (θ m) (θ (m + 1)) := by
    intro m hm
    have hm' := Finset.mem_range.2 hm
    have hc : Continuous fun τ => Function.uncurry (K m) (c x, τ) :=
      (hKcont m hm').comp_continuous (continuous_const.prodMk continuous_id)
        fun τ => ⟨hcx', trivial⟩
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (hθle m)]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (hθle m)).1
      (hc.intervalIntegrable _ _)).congr_fun (fun τ hτ => (hEq m hm' hτ).symm) measurableSet_Icc
  have hcirc : (∮ ζ in C(0, R), (ζ - c x κ)⁻¹ • f (subst x ζ)) = ∫ τ in (0 : ℝ)..2 * π, F τ := by
    rw [circleIntegral]
    exact intervalIntegral.integral_congr fun τ _ => (hF τ).symm
  rw [hcirc, hH, ← hθ0, ← hθN, ← intervalIntegral.sum_integral_adjacent_intervals hint]
  refine Finset.sum_congr rfl fun m hm => ?_
  refine (intervalIntegral.integral_congr ?_).symm
  rw [uIcc_of_le (hθle m)]
  exact hEq m hm

end Langlands.Cohomology.ArtinComparison
