import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Algebra.Monoid

/-! # Assembling a `ζ · y` factorization from pole data

In the proof of Waldspurger VI.4.1(ii) (printed pp. 312–313) the inner integral
`Y(ω, ε)` is a sum over `s ∈ W(G|M)` of `μ(ω) Φ_s(ω, ε)`, where `μ` vanishes along finitely
many root hyperplanes through the base point and `Φ_s(ω, ε)` has poles along the shifted
hyperplanes. Multiplying `Φ_s` by the root factors at `ω` and at the shifted point clears its
poles, and the zeros of `μ` absorb the factors at `ω`. What remains is a bounded ratio `ζ_s`
of root factors times a function `y_s` continuous up to `ε = 0`.

This module proves that bookkeeping step for arbitrary functions on a topological measure
space. The root factors are complex functions `ℓ_a(ω)` and `f_{s,a}(ω, ε)` with
`f_{s,a}(ω, 0) = ℓ_a(ω)` and `‖ℓ_a(ω)‖ ≤ B ‖f_{s,a}(ω, ε)‖`. In Waldspurger's chart
`ω = ω₀ ⊗ χ_λ` they are `ℓ_a = ⟨λ, α̌⟩` and `f_{s,a} = ⟨λ + 2ε s⁻¹ρ, α̌⟩`. There one can take
`B = 1`, since `⟨λ, α̌⟩` is imaginary and the shift is real.
-/

open Filter Topology MeasureTheory

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

variable {X : Type*} [TopologicalSpace X]

/-- A function continuous on `N₀ × [0, ε₀[` restricts, at a point `ω ∈ N₀`, to a function of
`ε` that tends to its value at `ε = 0` as `ε → 0⁺`. -/
theorem tendsto_nhdsGT_of_continuousOn_prod_Ico {N₀ : Set X} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {F : X × ℝ → ℂ} (hF : ContinuousOn F (N₀ ×ˢ Set.Ico 0 ε₀)) {ω : X} (hω : ω ∈ N₀) :
    Tendsto (fun ε : ℝ => F (ω, ε)) (𝓝[>] 0) (𝓝 (F (ω, 0))) := by
  have hcw : ContinuousWithinAt F (N₀ ×ˢ Set.Ico 0 ε₀) (ω, 0) :=
    hF (ω, 0) ⟨hω, Set.left_mem_Ico.2 hε₀⟩
  refine hcw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact ((continuous_const.prodMk continuous_id).tendsto' (0 : ℝ) (ω, 0) rfl).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact ⟨hω, Set.Ioo_subset_Ico_self hε⟩

/-- **Assembling the `ζ · y` factorization from pole data.** Let `N₀` be a set, `ε₀ > 0`,
and let `Y`, `L`, the density `dens`, and the finitely many terms `Φ s` be functions on a
topological measure space. Suppose there are root factors `ℓ a` and `f s a`, exponents
`e a`, a constant `B`, a function `h` continuous on `N₀` and functions `g s` continuous on
`N₀ × [0, ε₀[` such that

* `f s a` is continuous on `N₀ × [0, ε₀[`, `f s a ω 0 = ℓ a ω` on `N₀`, and
  `‖ℓ a ω‖ ≤ B ‖f s a ω ε‖` for `ω ∈ N₀` and `0 < ε < ε₀`;
* at almost every `ω ∈ N₀`, every `ℓ a ω` is nonzero,
  `dens ω = h ω ∏ₐ (ℓ a ω)^(2 e a)`, and for `0 < ε < ε₀`
  `g s ω ε = (∏ₐ (ℓ a ω f s a ω ε)^(e a)) Φ s ω ε` and `Y ω ε = Σ_s dens ω Φ s ω ε`;
* at almost every `ω ∈ N₀`, `Σ_s dens ω Φ s ω ε` tends to `L ω` as `ε → 0⁺`.

After reindexing `ι` by `Fin (Fintype.card ι)`, the functions
`ζ s ω ε = ∏ₐ (ℓ a ω / f s a ω ε)^(e a)` and `y s ω ε = h ω g s ω ε` give the local
factorization. Each `y s` is continuous on `N₀ × [0, ε₀[`. The `ζ s` are bounded on
`N₀ × ]0, ε₀[` and tend to `1` as `ε → 0⁺` at almost every point of `N₀`. Almost everywhere
on `N₀`, `Y = Σ_s ζ s y s` for `0 < ε < ε₀` and `Σ_s y s ω 0 = L ω`. -/
theorem exists_zeta_factorization_of_poleData [MeasurableSpace X] (μ : Measure X)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : X → ℝ → ℂ) (L dens : X → ℂ) (Φ : ι → X → ℝ → ℂ) {N₀ : Set X} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (B : ℝ) (ℓ : κ → X → ℂ) (e : κ → ℕ) (f : ι → κ → X → ℝ → ℂ)
    (h : X → ℂ) (g : ι → X → ℝ → ℂ)
    (hf_cont : ∀ s a, ContinuousOn (fun x : X × ℝ => f s a x.1 x.2) (N₀ ×ˢ Set.Ico 0 ε₀))
    (hf_zero : ∀ s a, ∀ ω ∈ N₀, f s a ω 0 = ℓ a ω)
    (hf_bound : ∀ s a, ∀ ω ∈ N₀, ∀ ε ∈ Set.Ioo 0 ε₀, ‖ℓ a ω‖ ≤ B * ‖f s a ω ε‖)
    (hh : ContinuousOn h N₀)
    (hg : ∀ s, ContinuousOn (fun x : X × ℝ => g s x.1 x.2) (N₀ ×ˢ Set.Ico 0 ε₀))
    (hℓ : ∀ᵐ ω ∂μ, ω ∈ N₀ → ∀ a, ℓ a ω ≠ 0)
    (hdens : ∀ᵐ ω ∂μ, ω ∈ N₀ → dens ω = h ω * ∏ a, ℓ a ω ^ (2 * e a))
    (hgΦ : ∀ᵐ ω ∂μ, ω ∈ N₀ → ∀ ε ∈ Set.Ioo 0 ε₀, ∀ s,
      g s ω ε = (∏ a, (ℓ a ω * f s a ω ε) ^ e a) * Φ s ω ε)
    (hY : ∀ᵐ ω ∂μ, ω ∈ N₀ → ∀ ε ∈ Set.Ioo 0 ε₀, Y ω ε = ∑ s, dens ω * Φ s ω ε)
    (hL : ∀ᵐ ω ∂μ, ω ∈ N₀ →
      Tendsto (fun ε => ∑ s, dens ω * Φ s ω ε) (𝓝[>] 0) (𝓝 (L ω))) :
    ∃ (n : ℕ) (ζ y : Fin n → X → ℝ → ℂ) (c : ℝ),
      (∀ k, ContinuousOn (fun x : X × ℝ => y k x.1 x.2) (N₀ ×ˢ Set.Ico 0 ε₀)) ∧
      (∀ k, ∀ ω ∈ N₀, ∀ ε ∈ Set.Ioo 0 ε₀, ‖ζ k ω ε‖ ≤ c) ∧
      (∀ᵐ ω ∂μ, ω ∈ N₀ → ∀ k, Tendsto (ζ k ω) (𝓝[>] 0) (𝓝 1)) ∧
      (∀ᵐ ω ∂μ, ω ∈ N₀ → ∀ ε ∈ Set.Ioo 0 ε₀, Y ω ε = ∑ k, ζ k ω ε * y k ω ε) ∧
      (∀ᵐ ω ∂μ, ω ∈ N₀ → ∑ k, y k ω 0 = L ω) := by
  set ζ : ι → X → ℝ → ℂ := fun s ω ε => ∏ a, (ℓ a ω / f s a ω ε) ^ e a with hζ
  set y : ι → X → ℝ → ℂ := fun s ω ε => h ω * g s ω ε with hy
  set B' : ℝ := max B 1 with hB'
  have hB'1 : (1 : ℝ) ≤ B' := le_max_right _ _
  -- continuity of `y`
  have hy_cont : ∀ k, ContinuousOn (fun x : X × ℝ => y k x.1 x.2) (N₀ ×ˢ Set.Ico 0 ε₀) := by
    intro k
    exact (hh.comp continuousOn_fst (fun x hx => hx.1)).mul (hg k)
  -- the root ratios are bounded by `B'`
  have hratio : ∀ s a, ∀ ω ∈ N₀, ∀ ε ∈ Set.Ioo 0 ε₀, ‖ℓ a ω / f s a ω ε‖ ≤ B' := by
    intro s a ω hω ε hε
    by_cases hf0 : f s a ω ε = 0
    · rw [hf0, div_zero, norm_zero]
      linarith
    · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hf0)]
      calc ‖ℓ a ω‖ ≤ B * ‖f s a ω ε‖ := hf_bound s a ω hω ε hε
        _ ≤ B' * ‖f s a ω ε‖ := by
          gcongr
          exact le_max_left _ _
  have hζ_bound : ∀ k, ∀ ω ∈ N₀, ∀ ε ∈ Set.Ioo 0 ε₀, ‖ζ k ω ε‖ ≤ ∏ a, B' ^ e a := by
    intro k ω hω ε hε
    simp only [hζ, norm_prod, norm_pow]
    exact Finset.prod_le_prod₀ (fun a _ => pow_nonneg (norm_nonneg _) _)
      (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hratio k a ω hω ε hε) _)
  -- the root ratios tend to `1` where the roots do not vanish
  have hζ_lim : ∀ ω ∈ N₀, (∀ a, ℓ a ω ≠ 0) → ∀ k, Tendsto (ζ k ω) (𝓝[>] 0) (𝓝 1) := by
    intro ω hω hne k
    have hprod : Tendsto (fun ε => ∏ a, (ℓ a ω / f k a ω ε) ^ e a) (𝓝[>] 0)
        (𝓝 (∏ a, (ℓ a ω / ℓ a ω) ^ e a)) := by
      refine tendsto_finsetProd _ (fun a _ => ?_)
      refine Tendsto.pow (Tendsto.div tendsto_const_nhds ?_ (hne a)) _
      have := tendsto_nhdsGT_of_continuousOn_prod_Ico hε₀ (hf_cont k a) hω
      simpa [hf_zero k a ω hω] using this
    simpa [div_self (hne _)] using hprod
  -- the pointwise factorization of each term
  have hterm : ∀ ω ∈ N₀, (∀ a, ℓ a ω ≠ 0) →
      dens ω = h ω * ∏ a, ℓ a ω ^ (2 * e a) →
      ∀ ε ∈ Set.Ioo 0 ε₀, (∀ s, g s ω ε = (∏ a, (ℓ a ω * f s a ω ε) ^ e a) * Φ s ω ε) →
      ∀ s, ζ s ω ε * y s ω ε = dens ω * Φ s ω ε := by
    intro ω hω hne hd ε hε hgs s
    have hf0 : ∀ a, f s a ω ε ≠ 0 := by
      intro a hfa
      have hb := hf_bound s a ω hω ε hε
      rw [hfa, norm_zero, mul_zero] at hb
      exact hne a (norm_le_zero_iff.1 hb)
    simp only [hζ, hy, hgs s, hd]
    have hfac : ∀ a, (ℓ a ω / f s a ω ε) ^ e a * (ℓ a ω * f s a ω ε) ^ e a =
        ℓ a ω ^ (2 * e a) := by
      intro a
      rw [← mul_pow, pow_mul]
      congr 1
      field_simp [hf0 a]
    calc (∏ a, (ℓ a ω / f s a ω ε) ^ e a) * (h ω * ((∏ a, (ℓ a ω * f s a ω ε) ^ e a) *
          Φ s ω ε))
        = h ω * (∏ a, ((ℓ a ω / f s a ω ε) ^ e a * (ℓ a ω * f s a ω ε) ^ e a)) *
            Φ s ω ε := by
          rw [Finset.prod_mul_distrib]; ring
      _ = h ω * (∏ a, ℓ a ω ^ (2 * e a)) * Φ s ω ε := by
          simp only [hfac]
  let index := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, ζ ∘ index, y ∘ index, ∏ a, B' ^ e a,
    fun k => hy_cont (index k), fun k => hζ_bound (index k), ?_, ?_, ?_⟩
  · filter_upwards [hℓ] with ω hne hω k
    exact hζ_lim ω hω (hne hω) (index k)
  · filter_upwards [hℓ, hdens, hgΦ, hY] with ω hne hd hgs hYω hω ε hε
    change Y ω ε = ∑ k, ζ (index k) ω ε * y (index k) ω ε
    rw [Equiv.sum_comp index (fun s => ζ s ω ε * y s ω ε), hYω hω ε hε]
    exact (Finset.sum_congr rfl fun s _ =>
      hterm ω hω (hne hω) (hd hω) ε hε (hgs hω ε hε) s).symm
  · filter_upwards [hℓ, hdens, hgΦ, hL] with ω hne hd hgs hLω hω
    have hlim : Tendsto (fun ε => ∑ s, ζ s ω ε * y s ω ε) (𝓝[>] 0)
        (𝓝 (∑ s, 1 * y s ω 0)) := by
      refine tendsto_finsetSum _ (fun s _ => ?_)
      exact (hζ_lim ω hω (hne hω) s).mul
        (tendsto_nhdsGT_of_continuousOn_prod_Ico hε₀ (hy_cont s) hω)
    have hev : (fun ε => ∑ s, ζ s ω ε * y s ω ε) =ᶠ[𝓝[>] 0]
        (fun ε => ∑ s, dens ω * Φ s ω ε) := by
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      exact Finset.sum_congr rfl fun s _ =>
        hterm ω hω (hne hω) (hd hω) ε hε (hgs hω ε hε) s
    have := tendsto_nhds_unique (hlim.congr' hev) (hLω hω)
    change (∑ k, y (index k) ω 0) = L ω
    rw [Equiv.sum_comp index (fun s => y s ω 0)]
    simpa using this

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
