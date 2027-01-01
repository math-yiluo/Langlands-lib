import Langlands.Analysis.DistributionSupportPowerStatement
import Langlands.Analysis.SliceSupportedDistribution
import Langlands.Analysis.ComplexDistributionRealTests
import Langlands.Analysis.CompactWeightedTestPullback

/-! # From a smooth zero set to support on a slice -/

noncomputable section

namespace Langlands.Analysis

open Set TopologicalSpace Metric Distribution
open scoped ContDiff Distributions Topology

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

private theorem power_flat {p f : E → ℝ} (hp : ContDiff ℝ ∞ p) (hf : ContDiff ℝ ∞ f)
    {x : E} (hx : p x = 0) (n : ℕ) : ∀ j < n, iteratedFDeriv ℝ j (fun y => p y ^ n * f y) x = 0 := by
  induction n with
  | zero => exact fun j hj => False.elim (Nat.not_lt_zero j hj)
  | succ n ih =>
    intro j hj
    simp_rw [pow_succ', mul_assoc]
    apply norm_le_zero_iff.mp
    refine (norm_iteratedFDeriv_mul_le hp ((hp.pow n).mul hf) x
      (n := j) (by exact_mod_cast le_top)).trans ?_
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i hij
    have hij' := Finset.mem_range.mp hij
    by_cases hi : i = 0
    · subst i
      rw [norm_iteratedFDeriv_zero, hx, norm_zero, mul_zero, zero_mul]
    · have he := ih (j - i) (by omega)
      rw [he, norm_zero, mul_zero]

/-- Pull a test back along the graph of `p`, then localize inside the domain. -/
private def graphTest (w : 𝓓(Ω, ℂ)) (p : E → ℝ) (hp : ContDiff ℝ ∞ p) :
    𝓓((⊤ : Opens (E × ℝ)), ℂ) →L[ℂ] 𝓓(Ω, ℂ) :=
  let K : Compacts E := ⟨tsupport w, w.hasCompactSupport⟩
  let F : E → E × ℝ := fun y => (y, p y)
  have hF : ContDiff ℝ ∞ F := contDiff_id.prodMk hp
  TestFunction.limitCLM ℂ (fun a => ⟨w * (a ∘ F), w.contDiff.mul (a.contDiff.comp hF),
      w.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans w.tsupport_subset⟩)
    (fun L _ => (TestFunction.ofSupportedInCLM ℂ (K := K) w.tsupport_subset).comp
      (compactWeightedTestPullback K L F w hF w.contDiff (Subset.refl _)))
    (fun _ _ _ => TestFunction.ext fun _ => rfl)

variable [FiniteDimensional ℝ E]

private theorem graph_supported (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (p : E → ℝ) (hp : ContDiff ℝ ∞ p)
    (hz : ∀ x ∈ Ω, x ∈ dsupport T → p x = 0) (w : 𝓓(Ω, ℂ)) :
    IsVanishingOn (complexDistributionRealTests (T.comp (graphTest w p hp)))
      {z : E × ℝ | z.2 ≠ 0} := by
  rw [isVanishingOn_complexDistributionRealTests_iff]
  intro a ha
  have hv : IsVanishingOn T (dsupport T)ᶜ := by
    apply isVanishingOn_of_locallyVanishing
    intro x hx
    obtain ⟨U, hu, ho, hux⟩ := (notMem_dsupport_iff x).mp hx
    exact ⟨U, ho, hux, hu⟩
  apply hv
  have hsub : tsupport (graphTest w p hp a) ⊆ (fun y => (y, p y)) ⁻¹' tsupport a := by
    apply closure_minimal _ (isClosed_tsupport a |>.preimage (continuous_id.prodMk hp.continuous))
    intro y hy
    apply subset_closure
    change a (y, p y) ≠ 0
    intro he
    exact hy (show w y * a (y, p y) = 0 by rw [he, mul_zero])
  exact fun y hy hs => ha (hsub hy) (hz y ((graphTest w p hp a).tsupport_subset hy) hs)

private theorem graph_power (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (p : E → ℝ) (hp : ContDiff ℝ ∞ p)
    (hz : ∀ x ∈ Ω, x ∈ dsupport T → p x = 0) (w : 𝓓(Ω, ℂ))
    (K : Compacts E) (b : ContDiffBump (0 : ℝ)) :
    ∃ m : ℕ, 0 < m ∧ ∀ a : 𝓓(Ω, ℝ), tsupport a ⊆ K →
      ∃ c : 𝓓(Ω, ℂ), T c = 0 ∧ ∀ y, c y = w y * ↑(p y ^ m * (a y * b (p y))) := by
  let L : Compacts (E × ℝ) := ⟨(K : Set E) ×ˢ closedBall (0 : ℝ) b.rOut,
    K.isCompact.prod (isCompact_closedBall _ _)⟩
  have hL : (L : Set (E × ℝ)) ⊆ (⊤ : Opens (E × ℝ)) := subset_univ _
  obtain ⟨m, hm⟩ := exists_order_annihilate_flat_on_slice _ (graph_supported T p hp hz w) L hL
  refine ⟨m+1, Nat.succ_pos _, fun a ha => ?_⟩
  let f : E × ℝ → ℝ := fun z => a z.1 * b z.2
  have hf : ContDiff ℝ ∞ f := (a.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd)
  have hs : Function.support (fun z : E × ℝ => z.2 ^ (m + 1) * f z) ⊆ L := by
    intro z hz'
    have hf' := right_ne_zero_of_mul hz'
    refine ⟨ha (subset_closure (left_ne_zero_of_mul hf')), ?_⟩
    rw [← b.tsupport_eq]
    exact subset_closure (right_ne_zero_of_mul hf')
  let d : 𝓓_{L}(E × ℝ, ℝ) := .of_support_subset ((contDiff_snd.pow (m+1)).mul hf) hs
  refine ⟨_, hm d ?_, fun _ => rfl⟩
  exact fun y j hj => power_flat contDiff_snd hf (x := (y, 0)) rfl (m+1) j (by omega)

/-- Give multiplication by a smooth function its continuous linear structure. -/
def multiplyTestCLM (p : E → ℂ) (hp : ContDiff ℝ ∞ p) : 𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ) :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ).flip hp

omit [FiniteDimensional ℝ E] in
theorem multiplyTestCLM_eq (p : E → ℂ) (hp : ContDiff ℝ ∞ p) (a : 𝓓(Ω, ℂ)) :
    multiplyTestCLM p hp a = multiplyTest p hp a := TestFunction.ext fun _ => rfl

/-- A local power of a smooth equation of the support kills the distribution. -/
theorem distributionSupportPower : DistributionSupportPower.{u} := by
  intro E _ _ _ Ω T p hp hz x hx hxT
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
  let w₀ : ContDiffBump x := ⟨r / 2, r, by positivity, by linarith⟩
  let w : 𝓓(Ω, ℂ) := ⟨Complex.ofRealCLM ∘ w₀, Complex.ofRealCLM.contDiff.comp w₀.contDiff,
    w₀.hasCompactSupport.comp_left Complex.ofRealCLM.map_zero,
    (tsupport_comp_subset Complex.ofRealCLM.map_zero _).trans (by rw [w₀.tsupport_eq]; exact hrΩ)⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let K : Compacts E := ⟨closedBall x w₀.rIn, isCompact_closedBall _ _⟩
  obtain ⟨m, hm, h⟩ := graph_power T p hp hz w K b
  let q : E → ℂ := fun y => (p y : ℂ) ^ m
  have hq : ContDiff ℝ ∞ q := (Complex.ofRealCLM.contDiff.comp hp).pow m
  let U := ball x w₀.rIn ∩ p ⁻¹' ball 0 b.rIn
  have ho : IsOpen U := isOpen_ball.inter (isOpen_ball.preimage hp.continuous)
  have hxU : x ∈ U := ⟨mem_ball_self w₀.rIn_pos,
    show p x ∈ ball 0 b.rIn by rw [hz x hx hxT]; exact mem_ball_self b.rIn_pos⟩
  refine ⟨m, hm, (notMem_dsupport_iff x).mpr ⟨U, ?_, ho, hxU⟩⟩
  change IsVanishingOn (T.comp (multiplyTestCLM q hq)) U
  rw [← isVanishingOn_complexDistributionRealTests_iff]
  intro a ha
  obtain ⟨c, hc, hce⟩ := h a (fun y hy => ball_subset_closedBall (ha hy).1)
  rw [complexDistributionRealTests_apply, ContinuousLinearMap.comp_apply]
  suffices multiplyTestCLM q hq (TestFunction.postcompCLM Complex.ofRealCLM a) = c by
    rw [this, hc]
  apply TestFunction.ext
  intro y
  rw [hce]
  change (p y : ℂ) ^ m * ↑(a y) = ↑(w₀ y) * ↑(p y ^ m * (a y * b (p y)))
  by_cases hy : y ∈ tsupport a
  · rw [w₀.one_of_mem_closedBall (ball_subset_closedBall (ha hy).1),
      b.one_of_mem_closedBall (ball_subset_closedBall (ha hy).2)]
    simp
  · simp [image_eq_zero_of_notMem_tsupport hy]

end Langlands.Analysis
