import Langlands.Analysis.SeveralComplex.HolomorphicSliceDivision
import Langlands.Analysis.Meromorphic.IdentityTheorem
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Division by a holomorphic function, uniformly in a parameter

Let `den` be holomorphic near `s₀` and not identically zero there, and let `num s x` be a family
of holomorphic functions of `s`, indexed by `x`. If for each `x` the quotient `num s x / den s` is
bounded near `s₀` (on a neighbourhood depending on `x`), then on one neighbourhood `V` of `s₀`,
independent of `x`, `num · x = den · H · x` for a family `H` holomorphic in `s`, and `H` is bounded
wherever `num` is (`exists_uniform_division`). `H` is the average of the quotient over one circle
in each of a family of parallel complex lines (`circleDivision`).
-/

noncomputable section

open Set Filter Metric
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis

section SeveralVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A direction and two radii adapted to a denominator: the complex lines through points near
`s₀` in the direction `u` map the disc of radius `2` into `U`, and on the line through `s₀` the
denominator has no zero `z` with `0 < ‖z‖ ≤ R`. -/
theorem exists_division_line {U : Set E} (hU : IsOpen U) {s₀ : E} (hs₀ : s₀ ∈ U)
    {den : E → ℂ} (hd : DifferentiableOn ℂ den U) (hdne : ¬ den =ᶠ[𝓝 s₀] 0) :
    ∃ (u : E) (δ R : ℝ), 0 < δ ∧ 0 < R ∧ R < 2 ∧
      (∀ s ∈ ball s₀ δ, MapsTo (fun z : ℂ => s + z • u) (ball 0 2) U) ∧
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → den (s₀ + z • u) ≠ 0 := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU s₀ hs₀
  have hδ' : 0 < δ / 4 := by positivity
  obtain ⟨y, hy, hyne⟩ : ∃ y ∈ ball s₀ (δ / 4), den y ≠ 0 := by
    by_contra! heq
    exact hdne (eventually_of_mem (ball_mem_nhds s₀ hδ') heq)
  let u := y - s₀
  have hu : ‖u‖ < δ / 4 := by simpa only [u, mem_ball, dist_eq_norm] using hy
  have hline (s : E) (hs : s ∈ ball s₀ (δ / 4)) :
      MapsTo (fun z : ℂ => s + z • u) (ball 0 2) U := by
    intro z hz
    apply hδU
    have hzs : dist (s + z • u) s = ‖z‖ * ‖u‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    have hz' : ‖z‖ ≤ 2 := le_of_lt (by simpa only [mem_ball, dist_zero_right] using hz)
    have hsz := mul_le_mul_of_nonneg_right hz' (norm_nonneg u)
    have ht := dist_triangle (s + z • u) s s₀
    rw [hzs] at ht
    exact mem_ball.mpr (by linarith [mem_ball.mp hs])
  let a (z : ℂ) := den (s₀ + z • u)
  have ha : AnalyticOnNhd ℂ a (ball 0 2) :=
    ((hd.comp (by fun_prop) (hline s₀ (mem_ball_self hδ')))).analyticOnNhd isOpen_ball
  have h1 : (1 : ℂ) ∈ ball 0 2 := by simp [mem_ball, dist_zero_right]
  have h0 : (0 : ℂ) ∈ ball 0 2 := mem_ball_self (by norm_num)
  have hane : a 1 ≠ 0 := by
    simpa only [a, u, one_smul, add_sub_cancel] using hyne
  have hfinite : analyticOrderAt a 0 ≠ ⊤ :=
    ha.analyticOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) 2).isPreconnected
      h1 h0 ((ha 1 h1).analyticOrderAt_eq_zero.mpr hane ▸ ENat.zero_ne_top)
  have hev := (ha 0 h0).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun h => hfinite (analyticOrderAt_eq_top.mpr h))
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hεa⟩ := Metric.mem_nhds_iff.mp hev
  let R := min ε 1 / 2
  have hR : 0 < R := half_pos (lt_min hε zero_lt_one)
  have hRε : R < ε := (half_lt_self (lt_min hε zero_lt_one)).trans_le (min_le_left _ _)
  have hR2 : R < 2 := by
    have := min_le_right ε (1 : ℝ)
    dsimp [R]
    linarith
  refine ⟨u, δ / 4, R, hδ', hR, hR2, hline, fun z hz0 hzR => ?_⟩
  exact hεa (show z ∈ ball 0 ε by
    simpa only [mem_ball, dist_zero_right] using hzR.trans_lt hRε) hz0

/-- On the lines through points close to `s₀`, the zeros of the denominator in the closed disc of
radius `R` concentrate near the centre. -/
theorem eventually_den_ne_zero_of_le {U : Set E} (hU : IsOpen U) {s₀ : E} {den : E → ℂ}
    (hd : DifferentiableOn ℂ den U) {u : E} {δ R : ℝ} (hR2 : R < 2)
    (hline : ∀ s ∈ ball s₀ δ, MapsTo (fun z : ℂ => s + z • u) (ball 0 2) U) (hδ : 0 < δ)
    (hzero : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → den (s₀ + z • u) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, ∀ z : ℂ, ε ≤ ‖z‖ → ‖z‖ ≤ R → den (s + z • u) ≠ 0 := by
  let A : Set ℂ := {z | ε ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  have hA : IsCompact A := by
    refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro z hz
      simpa only [mem_closedBall, dist_zero_right] using hz.2
  have key := hA.eventually_forall_of_forall_eventually (x₀ := s₀)
    (P := fun s z => den (s + z • u) ≠ 0) (fun z hz => ?_)
  · filter_upwards [key] with s hs z hz1 hz2
    exact hs z ⟨hz1, hz2⟩
  · have hz0 : z ≠ 0 := fun h => by
      have := hz.1
      rw [h, norm_zero] at this
      linarith
    have hzU : s₀ + z • u ∈ U := hline s₀ (mem_ball_self hδ)
      (by simpa only [mem_ball, dist_zero_right] using hz.2.trans_lt hR2)
    have hcont : ContinuousAt (fun p : E × ℂ => den (p.1 + p.2 • u)) (s₀, z) := by
      have hden : ContinuousAt den (s₀ + z • u) :=
        (hd.continuousOn.continuousAt (hU.mem_nhds hzU))
      have hlin : Continuous (fun p : E × ℂ => p.1 + p.2 • u) := by fun_prop
      exact ContinuousAt.comp (x := (s₀, z)) hden hlin.continuousAt
    exact hcont.eventually_ne (hzero z hz0 hz.2)

variable [FiniteDimensional ℂ E]

/-- **Uniform division.** Let `den` be holomorphic on the open set `U` and not identically zero
near `s₀ ∈ U`, and let `num s x` be holomorphic in `s ∈ U` for every `x`. Suppose that for every
`x`, `‖num s x‖ ≤ M ‖den s‖` for `s` in a neighbourhood of `s₀` (both depending on `x`). Then
there are an open neighbourhood `V ⊆ U` of `s₀` and a family `H s x`, holomorphic in `s ∈ V` for
every `x`, with `den s * H s x = num s x` on `V`. Moreover, for every set `C` of indices on which
`num` is bounded on `U × C`, `H` is bounded on `V × C`. -/
theorem exists_uniform_division {X : Type*} {U : Set E} (hU : IsOpen U) {s₀ : E} (hs₀ : s₀ ∈ U)
    {den : E → ℂ} (hd : DifferentiableOn ℂ den U) (hdne : ¬ den =ᶠ[𝓝 s₀] 0)
    {num : E → X → ℂ} (hn : ∀ x, DifferentiableOn ℂ (fun s => num s x) U)
    (hloc : ∀ x, ∃ N ∈ 𝓝 s₀, ∃ M : ℝ, ∀ s ∈ N, ‖num s x‖ ≤ M * ‖den s‖) :
    ∃ V : Set E, IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧ ∃ H : E → X → ℂ,
      (∀ x, DifferentiableOn ℂ (fun s => H s x) V) ∧
      (∀ x, ∀ s ∈ V, den s * H s x = num s x) ∧
      ∀ C : Set X, (∃ B : ℝ, ∀ s ∈ U, ∀ x ∈ C, ‖num s x‖ ≤ B) →
        ∃ M : ℝ, ∀ s ∈ V, ∀ x ∈ C, ‖H s x‖ ≤ M := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨u, δ, R, hδ, hR, hR2, hline, hzero⟩ := exists_division_line hU hs₀ hd hdne
  set r := R / 2 with hr_def
  have hr : 0 < r := by positivity
  have hrR : r < R := by rw [hr_def]; linarith
  have hev := eventually_den_ne_zero_of_le hU hd hR2 hline hδ hzero hr
  obtain ⟨ρ₀, hρ₀, hρ₀sub⟩ := Metric.mem_nhds_iff.mp hev
  set ρ := min ρ₀ δ / 2 with hρ_def
  have hρ : 0 < ρ := by positivity
  have hρρ₀ : closedBall s₀ ρ ⊆ ball s₀ ρ₀ := closedBall_subset_ball (by
    have := min_le_left ρ₀ δ
    rw [hρ_def]
    linarith)
  have hρδ : closedBall s₀ ρ ⊆ ball s₀ δ := closedBall_subset_ball (by
    have := min_le_right ρ₀ δ
    rw [hρ_def]
    linarith)
  have hcirc : ∀ s ∈ closedBall s₀ ρ, ∀ z ∈ sphere (0 : ℂ) r,
      s + z • u ∈ U ∧ den (s + z • u) ≠ 0 := by
    intro s hs z hz
    have hz' : ‖z‖ = r := by simpa only [mem_sphere, dist_zero_right] using hz
    refine ⟨hline s (hρδ hs) (by
      rw [mem_ball, dist_zero_right, hz']
      linarith), ?_⟩
    exact hρ₀sub (hρρ₀ hs) z (by rw [hz']) (by rw [hz']; exact hrR.le)
  -- A lower bound for the denominator on the circles.
  let Kc : Set E := (fun p : E × ℂ => p.1 + p.2 • u) '' (closedBall s₀ ρ ×ˢ sphere (0 : ℂ) r)
  have hKc : IsCompact Kc :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).image (by fun_prop)
  have hKcU : Kc ⊆ U := by
    rintro _ ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
    exact (hcirc s hs z hz).1
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ w ∈ Kc, m ≤ ‖den w‖ := by
    by_cases hne : Kc.Nonempty
    · obtain ⟨w₀, hw₀, hmin⟩ := hKc.exists_isMinOn hne (hd.continuousOn.mono hKcU).norm
      obtain ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩ := hw₀
      exact ⟨_, norm_pos_iff.mpr (hcirc s hs z hz).2, fun w hw => hmin hw⟩
    · exact ⟨1, one_pos, fun w hw => absurd ⟨w, hw⟩ hne⟩
  have hVU : ball s₀ ρ ⊆ U := by
    intro s hs
    simpa using hline s (hρδ (ball_subset_closedBall hs)) (mem_ball_self two_pos)
  refine ⟨ball s₀ ρ, isOpen_ball, mem_ball_self hρ, hVU,
    fun s x => circleDivision den (fun s => num s x) u r s, ?_, ?_, ?_⟩
  · intro x
    exact differentiableOn_circleDivision hU hd (hn x) u hr
      (fun s hs z hz => hcirc s (ball_subset_closedBall hs) z hz)
  · intro x
    obtain ⟨N, hN, M, hM⟩ := hloc x
    obtain ⟨η, hη, hηN⟩ := Metric.mem_nhds_iff.mp hN
    set ε' := min (r / 2) (η / (2 * (‖u‖ + 1))) with hε'_def
    have hε' : 0 < ε' := lt_min (by positivity) (by positivity)
    have hε'r : ε' < r := (min_le_left _ _).trans_lt (by linarith)
    have hε'u : ε' * ‖u‖ < η / 2 := by
      have h1 : ε' ≤ η / (2 * (‖u‖ + 1)) := min_le_right _ _
      have h2 : η / (2 * (‖u‖ + 1)) * ‖u‖ < η / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg u]
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg u)).trans_lt h2
    have hev' := eventually_den_ne_zero_of_le hU hd hR2 hline hδ hzero hε'
    obtain ⟨ρ', hρ', hρ'sub⟩ := Metric.mem_nhds_iff.mp hev'
    have hlocal : ∀ s ∈ ball s₀ (min ρ' (min ρ (η / 2))),
        den s * circleDivision den (fun s => num s x) u r s = num s x := by
      intro s hs
      have hs' : s ∈ ball s₀ ρ' := ball_subset_ball (min_le_left _ _) hs
      have hsρ : s ∈ ball s₀ ρ :=
        ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hs
      have hsη : dist s s₀ < η / 2 :=
        mem_ball.mp (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hs)
      have hsδ : s ∈ ball s₀ δ := hρδ (ball_subset_closedBall hsρ)
      have hlineR : MapsTo (fun z : ℂ => s + z • u) (ball 0 R) U :=
        (hline s hsδ).mono_left (ball_subset_ball hR2.le)
      -- The functions on the line through `s`.
      have hda : DifferentiableOn ℂ (fun t : ℂ => den (s + t • u)) (ball 0 2) :=
        hd.comp (by fun_prop) (hline s hsδ)
      have hnb : DifferentiableOn ℂ (fun t : ℂ => num (s + t • u) x) (ball 0 2) :=
        (hn x).comp (by fun_prop) (hline s hsδ)
      refine mul_circleDivision_eq hd u s hr hrR hlineR
        (fun z hz => (hcirc s (ball_subset_closedBall hsρ) z hz).2) ?_
      intro z hz
      have hz2 : z ∈ ball (0 : ℂ) 2 := ball_subset_ball hR2.le hz
      have hzR : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hz
      by_cases hdz : den (s + z • u) = 0
      · -- The zero lies near the centre, where the quotient is bounded.
        have hzε : ‖z‖ < ε' := by
          by_contra h
          exact hρ'sub hs' z (not_lt.mp h) hzR.le hdz
        have han : AnalyticOnNhd ℂ (fun t : ℂ => den (s + t • u)) (ball 0 2) :=
          hda.analyticOnNhd isOpen_ball
        have hr2 : (r : ℂ) ∈ ball (0 : ℂ) 2 := by
          rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
          linarith
        have hrne : den (s + (r : ℂ) • u) ≠ 0 :=
          (hcirc s (ball_subset_closedBall hsρ) (r : ℂ) (by simp [hr.le])).2
        have hfinite : analyticOrderAt (fun t : ℂ => den (s + t • u)) z ≠ ⊤ :=
          han.analyticOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) 2).isPreconnected
            hr2 hz2 ((han _ hr2).analyticOrderAt_eq_zero.mpr hrne ▸ ENat.zero_ne_top)
        have hpunct := (han z hz2).eventually_eq_zero_or_eventually_ne_zero.resolve_left
          (fun h => hfinite (analyticOrderAt_eq_top.mpr h))
        rw [eventually_nhdsWithin_iff] at hpunct
        obtain ⟨κ₁, hκ₁, hκ₁sub⟩ := Metric.mem_nhds_iff.mp
          (inter_mem hpunct (isOpen_ball.mem_nhds hz2))
        set κ := min κ₁ (ε' - ‖z‖) with hκ_def
        have hκ : 0 < κ := lt_min hκ₁ (by linarith)
        have hBline : ∀ t ∈ ball z κ, s + t • u ∈ N := by
          intro t ht
          apply hηN
          have htz : ‖t‖ < ε' := by
            have h1 := norm_le_norm_add_norm_sub' t z
            have h2 : ‖t - z‖ < ε' - ‖z‖ := by
              have := mem_ball.mp ht
              rw [dist_eq_norm] at this
              exact this.trans_le (min_le_right _ _)
            linarith [norm_sub_rev t z]
          have h3 : dist (s + t • u) s₀ ≤ dist s s₀ + ‖t‖ * ‖u‖ := by
            calc dist (s + t • u) s₀ ≤ dist (s + t • u) s + dist s s₀ := dist_triangle _ _ _
              _ = ‖t‖ * ‖u‖ + dist s s₀ := by rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
              _ = dist s s₀ + ‖t‖ * ‖u‖ := add_comm _ _
          have h4 : ‖t‖ * ‖u‖ ≤ ε' * ‖u‖ := mul_le_mul_of_nonneg_right htz.le (norm_nonneg u)
          exact mem_ball.mpr (by linarith)
        have hBsub : ball z κ ⊆ ball z κ₁ := ball_subset_ball (min_le_left _ _)
        let g : ℂ → ℂ := fun t => num (s + t • u) x / den (s + t • u)
        have hgd : DifferentiableOn ℂ g (ball z κ \ {z}) := by
          intro t ht
          have ht' := hκ₁sub (hBsub ht.1)
          have hne : den (s + t • u) ≠ 0 := ht'.1 ht.2
          exact ((hnb.differentiableAt (isOpen_ball.mem_nhds ht'.2)).div
            (hda.differentiableAt (isOpen_ball.mem_nhds ht'.2)) hne).differentiableWithinAt
        have hgb : BddAbove (norm ∘ g '' (ball z κ \ {z})) := by
          refine ⟨M, ?_⟩
          rintro _ ⟨t, ht, rfl⟩
          have ht' := hκ₁sub (hBsub ht.1)
          have hne : den (s + t • u) ≠ 0 := ht'.1 ht.2
          have hb := hM _ (hBline t ht.1)
          simp only [Function.comp_apply, g, norm_div]
          rw [div_le_iff₀ (norm_pos_iff.mpr hne)]
          exact hb
        have hG := Complex.differentiableOn_update_limUnder_of_bddAbove
          (ball_mem_nhds z hκ) hgd hgb
        refine ⟨Function.update g z (limUnder (𝓝[≠] z) g),
          hG.analyticAt (ball_mem_nhds z hκ), ?_⟩
        filter_upwards [ball_mem_nhds z hκ] with t ht
        by_cases htz : t = z
        · subst htz
          have hb := hM _ (hBline t ht)
          rw [hdz, norm_zero, mul_zero, norm_le_zero_iff] at hb
          rw [hb, hdz, zero_mul]
        · have ht' := hκ₁sub (hBsub ht)
          have hne : den (s + t • u) ≠ 0 := ht'.1 htz
          rw [Function.update_of_ne htz]
          simp only [g]
          rw [mul_div_cancel₀ _ hne]
      · -- Away from the zeros the quotient is analytic.
        have hcont : ContinuousAt (fun t : ℂ => den (s + t • u)) z :=
          (hda.differentiableAt (isOpen_ball.mem_nhds hz2)).continuousAt
        refine ⟨fun t => num (s + t • u) x / den (s + t • u), ?_, ?_⟩
        · exact ((hnb.analyticAt (isOpen_ball.mem_nhds hz2)).div
            (hda.analyticAt (isOpen_ball.mem_nhds hz2)) hdz)
        · filter_upwards [hcont.eventually_ne hdz] with t ht
          rw [mul_div_cancel₀ _ ht]
    -- The identity theorem on the ball.
    have hF : DifferentiableOn ℂ
        (fun s => den s * circleDivision den (fun s => num s x) u r s - num s x) (ball s₀ ρ) :=
      ((hd.mono hVU).mul (differentiableOn_circleDivision hU hd (hn x) u hr
        (fun s hs z hz => hcirc s (ball_subset_closedBall hs) z hz))).sub ((hn x).mono hVU)
    have h0 : (fun s => den s * circleDivision den (fun s => num s x) u r s - num s x)
        =ᶠ[𝓝 s₀] 0 := by
      filter_upwards [ball_mem_nhds s₀
        (show 0 < min ρ' (min ρ (η / 2)) from lt_min hρ' (lt_min hρ (by positivity)))] with s hs
      rw [hlocal s hs, sub_self, Pi.zero_apply]
    have hEq := Meromorphic.eqOn_zero_of_isPreconnected_of_eventuallyEq_zero hF isOpen_ball
      (convex_ball s₀ ρ).isPreconnected (mem_ball_self hρ) h0
    intro s hs
    exact sub_eq_zero.mp (hEq hs)
  · rintro C ⟨B, hB⟩
    refine ⟨B / m, fun s hs x hx => ?_⟩
    have hsρ := ball_subset_closedBall hs
    unfold circleDivision
    refine Real.norm_circleAverage_le_circleAverage_norm.trans ?_
    apply Real.circleAverage_mono_on_of_le_circle
    · apply ContinuousOn.circleIntegrable hr.le
      intro z hz
      have hz' : z ∈ sphere (0 : ℂ) r := by simpa [abs_of_pos hr] using hz
      obtain ⟨hzU, hzne⟩ := hcirc s hsρ z hz'
      have hlin : Continuous fun z : ℂ => s + z • u := by fun_prop
      have hc1 : ContinuousAt (fun z : ℂ => num (s + z • u) x) z :=
        ContinuousAt.comp (x := z) (g := fun w => num w x)
          ((hn x).continuousOn.continuousAt (hU.mem_nhds hzU)) hlin.continuousAt
      have hc2 : ContinuousAt (fun z : ℂ => den (s + z • u)) z :=
        ContinuousAt.comp (x := z) (g := den)
          (hd.continuousOn.continuousAt (hU.mem_nhds hzU)) hlin.continuousAt
      exact (hc1.div hc2 hzne).norm.continuousWithinAt
    · intro z hz
      have hz' : z ∈ sphere (0 : ℂ) r := by simpa [abs_of_pos hr] using hz
      obtain ⟨hzU, hzne⟩ := hcirc s hsρ z hz'
      have hmz := hm _ ⟨(s, z), ⟨hsρ, hz'⟩, rfl⟩
      rw [norm_div, div_le_div_iff₀ (norm_pos_iff.mpr hzne) hm0]
      have hB' := hB _ hzU x hx
      calc ‖num (s + z • u) x‖ * m ≤ B * m := mul_le_mul_of_nonneg_right hB' hm0.le
        _ ≤ B * ‖den (s + z • u)‖ := by
          apply mul_le_mul_of_nonneg_left hmz
          exact (norm_nonneg _).trans hB'

/-- Uniform division extends a continuous quotient given on a dense open set. Pointwise bounds
for the quotient along that set suffice, even when the centre is outside the set. -/
theorem exists_uniform_extension_of_division {X : Type*} {U D : Set E} (hU : IsOpen U)
    {s₀ : E} (hs₀ : s₀ ∈ U) (hDo : IsOpen D) (hDd : Dense D)
    {den : E → ℂ} (hd : DifferentiableOn ℂ den U) (hdne : ¬ den =ᶠ[𝓝 s₀] 0)
    {num Q : E → X → ℂ} (hn : ∀ x, DifferentiableOn ℂ (fun s => num s x) U)
    (hQ : ∀ x, ContinuousOn (fun s => Q s x) (U ∩ D))
    (heq : ∀ s ∈ U ∩ D, ∀ x, den s * Q s x = num s x)
    (hloc : ∀ x, ∃ M : ℝ, ∀ᶠ s in 𝓝[D] s₀, ‖Q s x‖ ≤ M) :
    ∃ V : Set E, IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧ ∃ H : E → X → ℂ,
      (∀ x, DifferentiableOn ℂ (fun s => H s x) V) ∧
      (∀ s ∈ V, ∀ x, den s * H s x = num s x) ∧
      (∀ s ∈ V ∩ D, ∀ x, Q s x = H s x) ∧
      V ∩ D ⊆ closure ((V ∩ D) ∩ {s | den s ≠ 0}) ∧
      ∀ C : Set X, (∃ B : ℝ, ∀ s ∈ U, ∀ x ∈ C, ‖num s x‖ ≤ B) →
        ∃ M : ℝ, ∀ s ∈ V, ∀ x ∈ C, ‖H s x‖ ≤ M := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU s₀ hs₀
  have hball : s₀ ∈ ball s₀ ρ := mem_ball_self hρ
  obtain ⟨s, hs, hsne⟩ : ∃ s ∈ ball s₀ ρ, den s ≠ 0 := by
    by_contra! hzero
    exact hdne (eventually_of_mem (ball_mem_nhds _ hρ) hzero)
  have hloc' : ∀ x, ∃ N ∈ 𝓝 s₀, ∃ M : ℝ, ∀ s ∈ N, ‖num s x‖ ≤ M * ‖den s‖ := by
    intro x
    obtain ⟨M, hM⟩ := hloc x
    obtain ⟨δ, hδ, hδM⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hM)
    have hBo : IsOpen (ball s₀ ρ ∩ ball s₀ δ) := isOpen_ball.inter isOpen_ball
    refine ⟨ball s₀ ρ ∩ ball s₀ δ, hBo.mem_nhds ⟨hball, mem_ball_self hδ⟩, M, ?_⟩
    intro t ht
    have htd := hDd.open_subset_closure_inter hBo ht
    refine ContinuousWithinAt.closure_le htd
      (((hn x).continuousOn.continuousAt (hU.mem_nhds (hρU ht.1))).norm.continuousWithinAt)
      ((continuousAt_const.mul
        ((hd.continuousOn.continuousAt (hU.mem_nhds (hρU ht.1))).norm)).continuousWithinAt) ?_
    intro z hz
    rw [← heq z ⟨hρU hz.1.1, hz.2⟩ x, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hδM hz.1.2 hz.2) (norm_nonneg _)
  obtain ⟨V, hVo, hV₀, hVball, H, hH, hmul, hbound⟩ :=
    exists_uniform_division isOpen_ball hball (hd.mono hρU) hdne (fun x => (hn x).mono hρU) hloc'
  have hVU := hVball.trans hρU
  have hcl := Meromorphic.subset_closure_inter_ne_zero (hd.mono hρU) isOpen_ball
    (convex_ball s₀ ρ).isPreconnected ⟨s, hs, hsne⟩ (hVo.inter hDo)
    (inter_subset_left.trans hVball)
  refine ⟨V, hVo, hV₀, hVU, H, hH, fun s hs x => hmul x s hs, ?_, hcl, ?_⟩
  · intro s hs x
    have hcancel : EqOn (fun t => Q t x) (fun t => H t x) ((V ∩ D) ∩ {t | den t ≠ 0}) := by
      intro t ht
      exact mul_left_cancel₀ ht.2 ((heq t ⟨hVU ht.1.1, ht.1.2⟩ x).trans (hmul x t ht.1.1).symm)
    exact hcancel.of_subset_closure ((hQ x).mono (inter_subset_inter_left _ hVU))
      ((hH x).continuousOn.mono inter_subset_left) inter_subset_left hcl hs
  · rintro C ⟨B, hB⟩
    exact hbound C ⟨B, fun s hs => hB s (hρU hs)⟩

end SeveralVariables

end Langlands.Analysis
