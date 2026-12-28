import Langlands.Stabilization.Ordinary.Spectral.FilteredSelection
import Langlands.Stabilization.Ordinary.Spectral.FilteredLimit

/-! # Separation with a finite discrete expansion at each radius -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Filter MeasureTheory
open scoped Convolution Topology Classical

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

open DiscretePowers

variable {V W Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {r k τ : ℝ} {B : ℝ → (V → ℂ) → ℂ}

/-- The same cutoff estimates hold on a larger strip. The twisting spaces and
all the affine parameters are unchanged. -/
theorem LeviEstimate.widen (h : LeviEstimate ρ r k τ B) {r' : ℝ} (hr : r ≤ r') :
    LeviEstimate ρ r' k τ B := by
  filter_upwards [h] with R hR
  obtain ⟨S, hτ, hS, C, J, Y, _, _, _, _, _, _, I, s, M, t, c, F, hF, he⟩ := hR
  let M' (j : J) : LeviFamily ρ r' (Y j) := ⟨(M j).base, fun v => ((M j).bound v).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg v)), (M j).u, (M j).inj, (M j).symmetry⟩
  refine ⟨S, hτ, hS, C, J, Y, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, I, s, M', t, c, F, hF, ?_⟩
  intro N hN g hg U hU hu
  apply he N hN g hg U hU
  intro y hy
  exact hu ⟨y.z, fun v => (y.bound v).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg v)),
    y.hermitian⟩ hy

/-- A scalar expansion in distinct Hermitian orbits, with finitely many
nonzero coefficients for each nonnegative radius before applying the test. -/
def FiniteExpansion (Z : Representatives ρ Ω) (B : ℝ → (V → ℂ) → ℂ) (d : ℝ → Ω → ℂ) : Prop :=
  ∀ t, 0 ≤ t → (Function.support (d t)).Finite ∧
    ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
      HasSum (fun κ => laplace g (Z.z κ) * d t κ) (B t g)

variable [Fintype W] {Z : Representatives ρ Ω} {d : ℝ → Ω → ℂ}

/-- After the finite set of radii is fixed, one test isolates a specified
label on all those radii simultaneously, even for labels outside the strip. -/
theorem FiniteExpansion.isolate (hd : FiniteExpansion Z B d) (S : Finset ℝ)
    (hS : ∀ t ∈ S, 0 ≤ t) (ω : Ω) :
    ∃ L : ℝ, 0 < L ∧ ∃ g, BoundedTest ρ L g ∧ laplace g (Z.z ω) ≠ 0 ∧
      ∀ N : ℝ, 0 < N → ∀ a, BoundedTest ρ N a → ∀ t ∈ S,
        B t (g ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] a) =
          laplace g (Z.z ω) * laplace a (Z.z ω) * d t ω := by
  have hs : (⋃ t ∈ S, Function.support (d t)).Finite :=
    S.finite_toSet.biUnion fun t ht => (hd t (hS t ht)).1
  obtain ⟨L, hL, g, hg, hω, hz⟩ := Z.finite_filter ω hs.toFinset
  refine ⟨L, hL, g, hg, hω, ?_⟩
  intro N hN a ha t ht
  rw [← ((hd t (hS t ht)).2 _ (add_pos hL hN) _ (hg.convolution ha)).tsum_eq,
    tsum_eq_single ω]
  · rw [laplace_convolution hg.smooth.continuous hg.compact ha.smooth.continuous ha.compact]
  · intro κ hκ
    by_cases h : d t κ = 0
    · rw [h, mul_zero]
    have hm := hs.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨t, ht, show κ ∈
      Function.support (d t) from h⟩)
    rw [laplace_convolution hg.smooth.continuous hg.compact ha.smooth.continuous ha.compact,
      hz κ hm hκ, zero_mul, zero_mul]

/-- A coefficient confined to one radius vanishes. No real-part bound on the
support of the discrete expansion is assumed. -/
theorem LeviEstimate.zero_of_finite (h : LeviEstimate ρ r k τ B) (hk : 0 < k)
    (hd : FiniteExpansion Z B d) (ω : Ω) (hz : ∀ t, 0 ≤ t → t ≠ τ → d t ω = 0) :
    d τ ω = 0 := by
  let r' := max r ‖Complex.reCLM.comp (Z.z ω)‖
  have hr' : 0 ≤ r' := (norm_nonneg _).trans (le_max_right _ _)
  have hb (v : V) : (Z.z ω v).re ≤ r' * ‖v‖ :=
    (le_abs_self _).trans (((Complex.reCLM.comp (Z.z ω)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)))
  obtain ⟨A⟩ := nonempty_selection (Z.point ω r' hb) hr' k
  obtain ⟨S, hτ, hS, hl⟩ := (h.widen (le_max_left _ _)).filtered_limit A hk
  obtain ⟨L, hL, g, hg, hω, he⟩ := hd.isolate S hS ω
  have hc : Tendsto (fun n => ∑ t ∈ S, B t (A.filteredPower g n)) atTop
      (𝓝 (laplace g (Z.z ω) * d τ ω)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hf (t : ℝ) (ht : t ∈ S) : B t (A.filteredPower g n) = laplace g (Z.z ω) * d t ω := by
      rw [Selection.filteredPower, he _ (mul_pos (Nat.cast_pos.mpr hn) A.pos) _
        (A.bounded n hn) t ht, A.scalar n hn, show laplace A.a (Z.z ω) = 1 from A.one,
        one_pow, mul_one]
    rw [Finset.sum_eq_single_of_mem τ hτ, hf τ hτ]
    intro t ht hne
    rw [hf t ht, hz t (hS t ht) hne, mul_zero]
  exact (mul_eq_zero.mp (tendsto_nhds_unique hc (hl L hL g hg))).resolve_left hω

end Langlands.Stabilization.Ordinary.Spectral.Multiplier
