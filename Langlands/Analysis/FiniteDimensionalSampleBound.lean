import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Contraction relative to finitely many samples -/

noncomputable section
set_option autoImplicit false
open Filter Set Topology
namespace Langlands.Analysis

variable {X : Type*}

/-- All sufficiently late values are small relative to an upper bound for a
fixed finite initial segment, uniformly in the evaluation point. -/
def HasSampleContraction (F : ℕ → X → ℂ) : Prop :=
  ∃ N : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (x : X) (M : ℝ), 0 ≤ M →
    (∀ k ≤ N, ‖F k x‖ ≤ M) → ‖F n x‖ ≤ ε * M

/-- Pointwise convergence to zero in a fixed finite-dimensional function space
implies contraction relative to a finite sample. -/
theorem hasSampleContraction_of_tendsto {F : ℕ → X → ℂ}
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (range F)))
    (h : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 0)) : HasSampleContraction F := by
  classical
  obtain ⟨ι,a,_,he,hi⟩ := exists_linearIndependent' ℂ F
  let V := Submodule.span ℂ (range (F ∘ a))
  have : FiniteDimensional ℂ V := by unfold V; rw [he]; exact hfin
  let b := Module.Basis.span hi
  let := FiniteDimensional.fintypeBasisIndex b
  let v : ℕ → V := fun n => ⟨F n,by
    unfold V
    rw [he]
    exact Submodule.subset_span (mem_range_self n)⟩
  have hv : Tendsto v atTop (𝓝 0) := by
    apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
    exact tendsto_pi_nhds.mpr h
  have hc (i : ι) : Tendsto (fun n => ‖b.repr (v n) i‖) atTop (𝓝 0) := by
    have h' := ((b.coord i).continuous_of_finiteDimensional.tendsto 0).comp hv
    rw [map_zero] at h'
    simpa only [norm_zero] using! h'.norm
  have hs : Tendsto (fun n => ∑ i, ‖b.repr (v n) i‖) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hc i)
  refine ⟨Finset.univ.sup a,fun ε hε => ?_⟩
  filter_upwards [hs.eventually (gt_mem_nhds hε)] with n hn x M hM hbound
  have heval : (∑ i, b.repr (v n) i * F (a i) x) = F n x := by
    have h' := congrArg (fun y : V => y.val x) (b.sum_repr (v n))
    simpa only [b,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,Module.Basis.coe_span_apply,smul_eq_mul,Function.comp_apply] using h'
  rw [← heval]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_of_lt hn) hM)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hbound (a i) (Finset.le_sup (f := a) (Finset.mem_univ i)))
    (norm_nonneg _)

/-- A single step length works for any finite family. The earlier index may
depend on the evaluation point and family member. -/
theorem exists_common_sample_step {I : Type*} [Finite I] {F : I → ℕ → X → ℂ}
    (h : ∀ i, HasSampleContraction (F i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ i x, ∃ k < n, ‖F i n x‖ ≤ ε * ‖F i k x‖ := by
  classical
  have hi (i) : ∀ᶠ n in atTop, ∀ x, ∃ k < n, ‖F i n x‖ ≤ ε * ‖F i k x‖ := by
    obtain ⟨N,hN⟩ := h i
    filter_upwards [hN ε hε,eventually_gt_atTop N] with n hn hn' x
    obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (Finset.Iic N) (fun k => ‖F i k x‖)
      ⟨N,Finset.mem_Iic.mpr le_rfl⟩
    exact ⟨k,lt_of_le_of_lt (Finset.mem_Iic.mp hk) hn',
      hn x _ (norm_nonneg _) fun l hl => hmax l (Finset.mem_Iic.mpr hl)⟩
  exact ((eventually_gt_atTop 0).and (eventually_all.mpr hi)).exists

/-- A bounded error and a contraction at a lower height give a global bound.
The height need not be discrete. -/
theorem le_of_height_contraction (h F : X → ℝ) (hh : ∀ x, 0 ≤ h x) {C : ℝ} (hC : 0 ≤ C)
    (step : ∀ x, F x ≤ C ∨ ∃ y, h y + 1 ≤ h x ∧ F x ≤ C + F y / 2) :
    ∀ x, F x ≤ 2 * C := by
  have hb (n : ℕ) : ∀ x, h x < n → F x ≤ 2 * C := by
    induction n with
    | zero =>
      intro x hx
      rw [Nat.cast_zero] at hx
      exact (not_lt_of_ge (hh x) hx).elim
    | succ n ih =>
      intro x hx
      rw [Nat.cast_succ] at hx
      rcases step x with hm | ⟨y,hy,hm⟩
      · linarith
      have := ih y (by linarith)
      linarith
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt (h x)
  exact hb n x hn

/-- Transfer contraction of a finite family of models to a bound for a function
of height. The model and common scale may change at each point. -/
theorem exists_bound_of_sample_contraction {I Z : Type*} [Finite I] {G : I → ℕ → Z → ℂ}
    (hg : ∀ i, HasSampleContraction (G i)) (h F : X → ℝ) (hh : ∀ x, 0 ≤ h x)
    (ha : ∀ n : ℕ, 0 < n → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, F x ≤ C ∨
      ∃ (i : I) (z : Z) (r : ℝ), 0 ≤ r ∧ F x ≤ C + r * ‖G i n z‖ ∧
        ∀ k < n, ∃ y, h y + 1 ≤ h x ∧ r * ‖G i k z‖ ≤ C + 2 * F y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, F x ≤ B := by
  obtain ⟨n,hn,hs⟩ := exists_common_sample_step hg (ε := 1 / 4) (by norm_num)
  obtain ⟨C,hC,hstep⟩ := ha n hn
  refine ⟨2 * (2 * C),by positivity,le_of_height_contraction h F hh (by positivity) ?_⟩
  intro x
  rcases hstep x with hm | ⟨i,z,r,hr,hm,hk⟩
  · left
    linarith
  obtain ⟨k,hkn,hsmall⟩ := hs i z
  obtain ⟨y,hy,hu⟩ := hk k hkn
  refine Or.inr ⟨y,hy,?_⟩
  linarith [mul_le_mul_of_nonneg_left hsmall hr]

end Langlands.Analysis
