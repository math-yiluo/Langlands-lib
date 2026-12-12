import Langlands.Analysis.SeveralComplex.ParametricHolomorphy
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected

/-! # Cauchy averages along inward complex lines -/

noncomputable section

set_option autoImplicit false

open Filter Metric Set
open scoped Real Topology

namespace Langlands.Analysis

/-- The disk centered at zero with its nonpositive real radius removed. -/
def rightSlitDisk (r : ℝ) : Set ℂ :=
  ball 0 r ∩ {t | 0 < t.re ∨ t.im ≠ 0}

theorem isOpen_rightSlitDisk (r : ℝ) : IsOpen (rightSlitDisk r) :=
  isOpen_ball.inter ((isOpen_lt continuous_const Complex.continuous_re).union
    (isOpen_ne_fun Complex.continuous_im continuous_const))

theorem isPreconnected_rightSlitDisk {r : ℝ} (hr : 0 < r) :
    IsPreconnected (rightSlitDisk r) := by
  let a : ℂ := (r / 2 : ℝ)
  have ha : a ∈ rightSlitDisk r := by
    refine ⟨?_, Or.inl (by simp [a, half_pos hr])⟩
    simp [a, mem_ball, dist_zero_right, abs_of_pos hr, half_lt_self hr]
  have hstar : StarConvex ℝ a (rightSlitDisk r) := by
    intro z hz s t hs ht hst
    refine ⟨(convex_ball (0 : ℂ) r ha.1 hz.1 hs ht hst), ?_⟩
    change 0 < (s • a + t • z).re ∨ (s • a + t • z).im ≠ 0
    rcases eq_or_lt_of_le ht with ht₀ | ht'
    · have hts : t = 0 := ht₀.symm
      have hss : s = 1 := by linarith
      simpa [hts, hss] using ha.2
    rcases hz.2 with hzre | hzim
    · left
      change 0 < z.re at hzre
      simpa [Complex.add_re, Complex.real_smul, Complex.mul_re, a] using
        add_pos_of_nonneg_of_pos (mul_nonneg hs (half_pos hr).le) (mul_pos ht' hzre)
    · right
      change z.im ≠ 0 at hzim
      simpa [Complex.add_im, Complex.real_smul, Complex.mul_im, a] using
        mul_ne_zero ht'.ne' hzim
  exact (hstar.isPathConnected ha).isConnected.isPreconnected

theorem ball_subset_closure_rightSlitDisk (r : ℝ) :
    ball (0 : ℂ) r ⊆ closure (rightSlitDisk r) := by
  intro z hz
  by_cases him : z.im = 0
  · let γ (t : ℝ) : ℂ := z + (t : ℂ) * Complex.I
    have hγ : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hlim : Tendsto γ (𝓝[Ioi (0 : ℝ)] 0) (𝓝 z) := by
      have h := hγ.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
      change Tendsto γ (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (γ 0)) at h
      simpa [γ] using h
    apply mem_closure_of_tendsto hlim
    filter_upwards [hlim.eventually (isOpen_ball.mem_nhds hz), self_mem_nhdsWithin] with t ht htpos
    refine ⟨ht, Or.inr ?_⟩
    have ht' : 0 < t := htpos
    simpa [γ, Complex.add_im, Complex.mul_im, him] using ht'.ne'
  · exact subset_closure ⟨hz, Or.inr him⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Parameters whose affine circle stays in the specified domain. -/
def affineCircleDomain (U : Set E) (d : E) (ρ : ℝ) : Set E :=
  {z | ∀ t ∈ sphere (0 : ℂ) ρ, z + t • d ∈ U}

theorem isOpen_affineCircleDomain {U : Set E} (hU : IsOpen U) (d : E) (ρ : ℝ) :
    IsOpen (affineCircleDomain U d ρ) := by
  refine isOpen_iff_eventually.mpr fun z hz => (isCompact_sphere (0 : ℂ) ρ).eventually_forall_of_forall_eventually
    (P := fun z t => z + t • d ∈ U) fun t ht => ?_
  have hline : Continuous fun p : E × ℂ => p.1 + p.2 • d :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  exact (hU.preimage hline).mem_nhds (hz t ht)

/-- The Cauchy average along the affine circle of radius `ρ` in direction `d`. -/
def affineCircleAverage (f : E → F) (d : E) (ρ : ℝ) (z : E) : F :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ t in C(0, ρ), t⁻¹ • f (z + t • d)

omit [CompleteSpace F] in
theorem differentiableOn_affineCircleAverage [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : DifferentiableOn ℂ f U) (d : E) {ρ : ℝ} (hρ : 0 < ρ) :
    DifferentiableOn ℂ (affineCircleAverage f d ρ) (affineCircleDomain U d ρ) := by
  let W := affineCircleDomain U d ρ
  have ht0 {t : ℂ} (ht : t ∈ sphere (0 : ℂ) |ρ|) : t ≠ 0 := by
    rintro rfl
    exact hρ.ne (by simpa [abs_of_pos hρ] using ht)
  have hmap : MapsTo (fun p : E × ℂ => p.1 + p.2 • d) (W ×ˢ sphere (0 : ℂ) |ρ|) U := by
    intro p hp
    exact hp.1 p.2 (by simpa only [abs_of_pos hρ] using hp.2)
  have hline : Continuous fun p : E × ℂ => p.1 + p.2 • d :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have hcont : ContinuousOn (fun p : E × ℂ => p.2⁻¹ • f (p.1 + p.2 • d))
      (W ×ˢ sphere (0 : ℂ) |ρ|) :=
    (continuous_snd.continuousOn.inv₀ (fun _ hp => ht0 hp.2)).smul
      (hf.continuousOn.comp hline.continuousOn hmap)
  have hdiff (t : ℂ) (ht : t ∈ sphere (0 : ℂ) |ρ|) :
      DifferentiableOn ℂ (fun z => t⁻¹ • f (z + t • d)) W := by
    have hshift : MapsTo (fun z : E => z + t • d) W U :=
      fun z hz => hmap (x := (z, t)) ⟨hz, ht⟩
    exact (hf.comp (differentiable_id.add_const (t • d)).differentiableOn hshift).const_smul _
  exact (SeveralComplex.differentiableOn_circleIntegral_of_continuousOn
    (G := fun z t => t⁻¹ • f (z + t • d)) (c := 0) (R := ρ)
    (isOpen_affineCircleDomain hU d ρ) hcont hdiff).const_smul _

/-- A Cauchy average agrees at the center with a comparison germ when the two
functions agree along a positive real interval and remain holomorphic on the
slit disk. The transport function is also continuous at the whole circle. -/
theorem affineCircleAverage_eq_of_agree_positive_real {U V : Set E}
    {f g : E → F} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V)
    {d x : E} {ρ : ℝ} (hρ : 0 < ρ) (hx : x ∈ affineCircleDomain U d ρ)
    (hslit : MapsTo (fun t : ℂ => x + t • d) (rightSlitDisk (2 * ρ)) U)
    (hdisc : MapsTo (fun t : ℂ => x + t • d) (ball 0 (2 * ρ)) V)
    {ε : ℝ} (hε : 0 < ε)
    (heq : ∀ s ∈ Ioo (0 : ℝ) ε, f (x + (s : ℂ) • d) = g (x + (s : ℂ) • d)) :
    affineCircleAverage f d ρ x = g x := by
  let γ (t : ℂ) := x + t • d
  let W := rightSlitDisk (2 * ρ)
  have hγ : Differentiable ℂ γ := (differentiable_id.smul_const d).const_add x
  have hfW : AnalyticOnNhd ℂ (f ∘ γ) W :=
    (hf.comp hγ.differentiableOn hslit).analyticOnNhd (isOpen_rightSlitDisk _)
  have hgW : AnalyticOnNhd ℂ (g ∘ γ) W :=
    (hg.comp hγ.differentiableOn (hdisc.mono_left inter_subset_left)).analyticOnNhd
      (isOpen_rightSlitDisk _)
  let b := min ε ρ / 2
  have hb : 0 < b := half_pos (lt_min hε hρ)
  have hbρ : b < ρ := (half_lt_self (lt_min hε hρ)).trans_le (min_le_right _ _)
  have hbε : b < ε := (half_lt_self (lt_min hε hρ)).trans_le (min_le_left _ _)
  have hbW : (b : ℂ) ∈ W := by
    refine ⟨?_, Or.inl (by simpa using hb)⟩
    simpa [mem_ball, dist_zero_right, abs_of_pos hb] using (show b < 2 * ρ by linarith)
  have hbcl : (b : ℂ) ∈ closure ({t | (f ∘ γ) t = (g ∘ γ) t} \ {(b : ℂ)}) := by
    apply mem_closure_of_tendsto (Complex.continuous_ofReal.continuousAt.continuousWithinAt
      (s := Ioi b) (x := b))
    have hIoo : ∀ᶠ s in 𝓝 b, s ∈ Ioo (0 : ℝ) ε := isOpen_Ioo.mem_nhds ⟨hb, hbε⟩
    filter_upwards [hIoo.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hsb
    have hsb' : b < s := hsb
    exact ⟨heq s hs, by simpa using hsb'.ne'⟩
  have hW : EqOn (f ∘ γ) (g ∘ γ) W :=
    hfW.eqOn_of_preconnected_of_mem_closure hgW
      (isPreconnected_rightSlitDisk (by positivity)) hbW hbcl
  have hsub : sphere (0 : ℂ) ρ ⊆ ball 0 (2 * ρ) := sphere_subset_ball (by linarith)
  have hUnion : W ∪ sphere (0 : ℂ) ρ ⊆ ball 0 (2 * ρ) :=
    union_subset inter_subset_left hsub
  have heqc : EqOn (f ∘ γ) (g ∘ γ) (sphere (0 : ℂ) ρ) := by
    refine (hW.of_subset_closure ?_ ?_ subset_union_left
      (union_subset subset_closure (hsub.trans (ball_subset_closure_rightSlitDisk _)))).mono
      subset_union_right
    · exact hf.continuousOn.comp hγ.continuous.continuousOn (fun _ ht => ht.elim
        (fun ht => hslit ht) (fun ht => hx _ ht))
    · exact hg.continuousOn.comp hγ.continuous.continuousOn (hdisc.mono_left hUnion)
  have hInt : (∮ t in C(0, ρ), t⁻¹ • f (γ t)) = ∮ t in C(0, ρ), t⁻¹ • g (γ t) :=
    circleIntegral.integral_congr hρ.le fun t ht => congrArg (t⁻¹ • ·) (heqc ht)
  unfold affineCircleAverage
  rw [show (fun t : ℂ => t⁻¹ • f (x + t • d)) = (fun t => t⁻¹ • f (γ t)) from rfl, hInt]
  have hgd : DifferentiableOn ℂ (g ∘ γ) (closedBall 0 ρ) :=
    hg.comp hγ.differentiableOn (hdisc.mono_left (closedBall_subset_ball (by linarith)))
  simpa only [sub_zero, Function.comp_apply, γ, zero_smul, add_zero] using
    (hgd.mono closure_ball_subset_closedBall).diffContOnCl
      |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_self hρ)

end Langlands.Analysis
