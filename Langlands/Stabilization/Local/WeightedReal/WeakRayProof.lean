import Langlands.Stabilization.Local.WeightedReal.WeakRay
import Langlands.Analysis.Meromorphic.WeakHolomorphy

/-! # Norm-meromorphic restrictions from weak meromorphic families -/

noncomputable section

open Filter Metric Set Complex Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
open scoped Topology Manifold NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u

namespace WeakRay

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem weak_continuous (h : ℂ → V) (W : Set ℂ) (ho : IsOpen W)
    (hw : ∀ φ : StrongDual ℂ V, DifferentiableOn ℂ (fun z => φ (h z)) W) : ContinuousOn h W := by
  let g : ℂ → ℂ →L[ℂ] V := fun z => (ContinuousLinearMap.id ℂ ℂ).smulRight (h z)
  have hg (v : ℂ) (φ : StrongDual ℂ V) : DifferentiableOn ℂ (fun z => φ (g z v)) W := by
    simpa [g, smul_eq_mul] using (hw φ).const_mul v
  intro z hz
  have h' : ContinuousAt (fun w => g w 1) z :=
    (WeakHolomorphy.continuousAt_of_weak ho hg hz).clm_apply continuousAt_const
  simpa [g] using h'.continuousWithinAt (s := W)

private theorem map_circle (φ : StrongDual ℂ V) (h : ℂ → V) {R : ℝ}
    (hh : CircleIntegrable h 0 R) : φ (∮ z in C(0, R), h z) = ∮ z in C(0, R), φ (h z) := by
  unfold circleIntegral
  rw [← φ.intervalIntegral_comp_comm hh.out]
  simp only [map_smul]

private theorem weak_analytic (h : ℂ → V) (W : Set ℂ) (ho : IsOpen W) (h0 : 0 ∈ W)
    (hw : ∀ φ : StrongDual ℂ V, DifferentiableOn ℂ (fun z => φ (h z)) W) : AnalyticAt ℂ h 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h0)
  let R : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hR : 0 < R := by exact_mod_cast (half_pos hr : 0 < (R : ℝ))
  have hR' : 0 < (R : ℝ) := half_pos hr
  have hd : closedBall (0 : ℂ) R ⊆ W := (closedBall_subset_ball (half_lt_self hr)).trans hsub
  have hc := (weak_continuous h W ho hw).mono (sphere_subset_closedBall.trans hd)
  have hp := hasFPowerSeriesOn_cauchy_integral (hc.circleIntegrable R.2) hR
  apply hp.analyticAt.congr
  filter_upwards [ball_mem_nhds (0 : ℂ) hR'] with w hw'
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro φ
  have hi : CircleIntegrable (fun z => (z - w)⁻¹ • h z) 0 R := by
    apply ContinuousOn.circleIntegrable R.2
    have he (z : ℂ) (hz : z ∈ sphere 0 R) : z - w ≠ 0 := by
      apply sub_ne_zero.mpr
      rintro rfl
      exact ne_of_lt (mem_ball.mp hw') (mem_sphere.mp hz)
    exact ((continuousOn_id.sub (continuousOn_const (c := w))).inv₀ he).smul hc
  rw [map_smul, map_circle φ _ hi]
  simp only [map_smul]
  rw [((hw φ).mono hd).circleIntegral_sub_inv_smul hw', inv_smul_smul₀ two_pi_I_ne_zero]

variable {n : ℕ}

private def line (ξ : Fin n → ℝ) : ℂ →L[ℂ] (Fin n → ℂ) :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (realSlice 0 ξ)

private theorem line_real (ξ : Fin n → ℝ) (t : ℝ) :
    line ξ (t : ℂ) = realSlice 0 (t • ξ) := by
  ext j
  simp [line, realSlice, mul_left_comm]

private theorem real_cont (z : Fin n → ℂ) : Continuous (realSlice z) := by
  unfold realSlice
  fun_prop

private theorem real_zero (z : Fin n → ℂ) : realSlice z 0 = z := by
  ext i
  simp [realSlice]

private def directions (g : (Fin n → ℂ) → ℂ) (r : ℝ) : Set (Fin n → ℝ) :=
  {ξ | ∃ t : ℝ, realSlice 0 (t • ξ) ∈ ball 0 r ∧ g (realSlice 0 (t • ξ)) ≠ 0}

private theorem open_directions {g : (Fin n → ℂ) → ℂ} {r : ℝ}
    (hg : DifferentiableOn ℂ g (ball 0 r)) : IsOpen (directions g r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ξ ⟨t, ht, hn⟩
  let f := fun x : Fin n → ℝ => realSlice 0 (t • x)
  have hs : Continuous (fun x : Fin n → ℝ => t • x) := by fun_prop
  have hc : ContinuousAt f ξ := ((real_cont 0).comp hs).continuousAt
  have ha : ContinuousAt g (f ξ) := hg.continuousOn.continuousAt (isOpen_ball.mem_nhds ht)
  have hcg : ContinuousAt (g ∘ f) ξ := ha.comp hc
  have hb : ∀ᶠ η in 𝓝 ξ, f η ∈ ball 0 r := hc.eventually (isOpen_ball.eventually_mem ht)
  have hne : ∀ᶠ η in 𝓝 ξ, (g ∘ f) η ≠ 0 := hcg.eventually_ne hn
  change ∀ᶠ η in 𝓝 ξ, η ∈ directions g r
  filter_upwards [hb, hne] with η hη hnη
  exact ⟨t, hη, hnη⟩

private theorem dense_directions {g : (Fin n → ℂ) → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball 0 r)) (hn : ∃ z ∈ ball 0 r, g z ≠ 0) :
    Dense (directions g r) := by
  intro ξ
  rw [_root_.mem_closure_iff]
  intro B hB hξ
  by_contra hempty
  have hc : Continuous (fun t : ℝ => realSlice 0 (t • ξ)) :=
    (real_cont 0).comp (continuous_id.smul continuous_const)
  have h0 : realSlice 0 ((0 : ℝ) • ξ) ∈ ball 0 r := by
    rw [zero_smul, real_zero]
    exact mem_ball_self hr
  have hp : ∀ᶠ t in 𝓝[≠] (0 : ℝ), realSlice 0 (t • ξ) ∈ ball 0 r :=
    hc.continuousAt.continuousWithinAt.eventually (isOpen_ball.eventually_mem h0)
  obtain ⟨t, ht, ht'⟩ := (hp.and eventually_mem_nhdsWithin).exists
  change t ≠ 0 at ht'
  let z := realSlice 0 (t • ξ)
  have hz : z ∈ ball 0 r := ht
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
  have hmem : ∀ᶠ y : Fin n → ℝ in 𝓝 0, ξ + t⁻¹ • y ∈ B ∧ realSlice z y ∈ ball 0 r := by
    have h1 : Continuous (fun y : Fin n → ℝ => ξ + t⁻¹ • y) := by fun_prop
    exact (h1.continuousAt.eventually (hB.eventually_mem (by simpa using hξ))).and
      ((real_cont z).continuousAt.eventually (isOpen_ball.eventually_mem (by rwa [real_zero])))
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hmem
  have he : ∀ y : Fin n → ℝ, ‖y‖ < δ → g (realSlice z y) = 0 := by
    intro y hy
    obtain ⟨hyB, hy'⟩ := hd (mem_ball_zero_iff.mpr hy)
    by_contra hny
    have heq : realSlice 0 (t • (ξ + t⁻¹ • y)) = realSlice z y := by
      rw [smul_add, smul_inv_smul₀ ht']
      ext j
      simp [realSlice, z, mul_add]
    exact hempty ⟨_, hyB, t, heq.symm ▸ hy', heq.symm ▸ hny⟩
  have hzero := eqOn_zero_of_realSlice (hg.mono hsub) hδ he
  obtain ⟨w, hw, hw'⟩ := hn
  exact hw' (eqOn_zero_of_convex_of_eventuallyEq_zero hg isOpen_ball (convex_ball _ _) hz
    (hzero.eventuallyEq_of_mem (ball_mem_nhds _ hε)) hw)

private theorem nonzero_line {g : (Fin n → ℂ) → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball 0 r)) {ξ : Fin n → ℝ} (hξ : ξ ∈ directions g r) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), g (line ξ t) ≠ 0 := by
  let D := line ξ ⁻¹' ball 0 r
  have hD : IsOpen D := isOpen_ball.preimage (line ξ).continuous
  have h0 : (0 : ℂ) ∈ D := by simpa [D] using hr
  have hd : DifferentiableOn ℂ (g ∘ line ξ) D :=
    hg.comp (line ξ).differentiable.differentiableOn (mapsTo_preimage _ _)
  apply (hd.analyticAt (hD.mem_nhds h0)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro he
  have hc : Convex ℝ D := (convex_ball _ _).linear_preimage ((line ξ).restrictScalars ℝ).toLinearMap
  obtain ⟨t, ht, hn⟩ := hξ
  rw [← line_real] at ht hn
  exact hn (eqOn_zero_of_convex_of_eventuallyEq_zero hd hD hc h0 he ht)

private theorem restrict_line (F : (Fin n → ℂ) → V) (U : Set (Fin n → ℂ))
    (hf : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) F U) (hU : HasLocalDivisor U) :
    ∃ A : Set (Fin n → ℝ), IsOpen A ∧ Dense A ∧ ∀ ξ ∈ A,
      (∀ᶠ t in 𝓝[≠] (0 : ℝ), realSlice 0 (t • ξ) ∈ U) ∧
      MeromorphicAt (fun t : ℝ => F (realSlice 0 (t • ξ))) 0 := by
  obtain ⟨W, b, hW, hcW, h0W, hb, hnb, hUb⟩ := hU
  obtain ⟨O, hO, hcO, h0O, g, h, hg, hng, hh, hq⟩ := hf.2.2.2 0
  rw [mdifferentiableOn_iff_differentiableOn] at hg
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp ((hW.inter hO).mem_nhds ⟨h0W, h0O⟩)
  have hw := hsub.trans inter_subset_left
  have ho := hsub.trans inter_subset_right
  have hprod : DifferentiableOn ℂ (b * g) (ball 0 r) := (hb.mono hw).mul (hg.mono ho)
  have hn := exists_mul_ne_zero_of_isOpen_subset hb hW hcW hnb hg hO hcO.isPreconnected hng
    isOpen_ball hw ho ⟨0, mem_ball_self hr⟩
  refine ⟨directions (b * g) r, open_directions hprod, dense_directions hr hprod hn, ?_⟩
  intro ξ hξ
  let D := line ξ ⁻¹' O
  have hD : IsOpen D := hO.preimage (line ξ).continuous
  have h0 : (0 : ℂ) ∈ D := by simpa [D] using h0O
  have ha : AnalyticAt ℂ (h ∘ line ξ) 0 := by
    apply weak_analytic _ D hD h0
    intro φ
    exact (mdifferentiableOn_iff_differentiableOn.mp (hh φ)).comp
      (line ξ).differentiable.differentiableOn (mapsTo_preimage _ _)
  have hd : DifferentiableOn ℂ (g ∘ line ξ) D :=
    hg.comp (line ξ).differentiable.differentiableOn (mapsTo_preimage _ _)
  have hgd := hd.analyticAt (hD.mem_nhds h0)
  have hgood : ∀ᶠ t in 𝓝[≠] (0 : ℂ), line ξ t ∈ U ∩ O ∧ g (line ξ t) ≠ 0 := by
    have ht : ∀ᶠ t in 𝓝 (0 : ℂ), line ξ t ∈ ball 0 r :=
      (line ξ).continuous.continuousAt.eventually (isOpen_ball.eventually_mem (by simpa using hr))
    filter_upwards [ht.filter_mono nhdsWithin_le_nhds, nonzero_line hr hprod hξ] with t ht' hn'
    exact ⟨⟨hUb _ (hw ht') (left_ne_zero_of_mul hn'), ho ht'⟩, right_ne_zero_of_mul hn'⟩
  have hm : MeromorphicAt (F ∘ line ξ) 0 := by
    apply (hgd.meromorphicAt.inv.smul ha.meromorphicAt).congr
    filter_upwards [hgood] with t ht
    change (g (line ξ t))⁻¹ • h (line ξ t) = F (line ξ t)
    rw [← hq _ ht.1, inv_smul_smul₀ ht.2]
  constructor
  · have ht : Tendsto ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      have ha' : Tendsto ofReal (𝓝[≠] (0 : ℝ)) (𝓝 (ofReal 0)) :=
        continuous_ofReal.continuousAt.continuousWithinAt
      rw [ofReal_zero] at ha'
      refine ⟨ha', ?_⟩
      filter_upwards [eventually_mem_nhdsWithin] with t ht' using ofReal_ne_zero.mpr ht'
    filter_upwards [ht.eventually hgood] with t ht'
    rw [← line_real]
    exact ht'.1.1
  · have he : (fun t : ℝ => F (realSlice 0 (t • ξ))) = (F ∘ line ξ) ∘ ofReal := by
      funext t
      simp only [Function.comp_apply, line_real]
    rw [he]
    exact MeromorphicAt.comp_analyticAt (by simpa using hm) (ofRealCLM.analyticAt _)

end WeakRay

/-- The analytic restriction and the choice of an open dense set of directions. -/
theorem weakRay : WeakRayStatement.{u} := by
  intro V _ _ _
  exact ⟨WeakRay.weak_analytic, fun _ => WeakRay.restrict_line⟩

end Langlands.Stabilization.Local.WeightedReal
