import Langlands.Stabilization.Local.WeightedReal.AxisRemovable
import Langlands.Analysis.Meromorphic.ImaginaryHolomorphicExtension
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic

/-! # Bounded finite-dimensional families with real root hyperplane poles -/

noncomputable section

open Filter Set Metric Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
open Langlands.Analysis.Meromorphic.ImaginaryHyperplane
open scoped Topology Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v

namespace AxisRemovable

variable {n : ℕ} {D : Set (Fin n → ℂ)}

private theorem slice_analytic (x : Fin n → ℝ) : AnalyticAt ℝ (realSlice 0) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  have hi := (Complex.ofRealCLM.analyticAt _).comp
    ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).analyticAt x)
  exact analyticAt_const.add (analyticAt_const.mul hi)

private theorem imaginary (s : Fin n → ℂ) (hs : ∀ j, (s j).re = 0) :
    realSlice 0 (fun j => (s j).im) = s := by
  funext i
  apply Complex.ext <;> simp [realSlice, hs]

private theorem scalar {κ : Type*} [Fintype κ] (l : κ → (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (hr : ∀ k (x : Fin n → ℝ), (l k (fun j => (x j : ℂ))).im = 0)
    (hn : ∀ k, ∃ x : Fin n → ℝ, l k (fun j => (x j : ℂ)) ≠ 0)
    {f : (Fin n → ℂ) → ℂ} (ho : IsOpen D) (hd : Dense (realSlice 0 ⁻¹' D))
    (hf : DifferentiableOn ℂ f D) {C : ℝ}
    (hb : ∀ x : Fin n → ℝ, realSlice 0 x ∈ D → ‖f (realSlice 0 x)‖ ≤ C)
    {z : Fin n → ℂ} (hz : ∀ i, (z i).re = 0) {W : Set (Fin n → ℂ)} (hW : IsOpen W)
    (hzw : z ∈ W) {h : (Fin n → ℂ) → ℂ} (hh : DifferentiableOn ℂ h W)
    (he : ∀ s ∈ W, s ∈ D → h s = (∏ k, l k (s - z)) * f s) : z ∈ extensionDomain f D := by
  let p := fun s => ∏ k, l k (s - z)
  have hp : Continuous p := continuous_finsetProd _ fun k _ =>
    (l k).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have bound (s : Fin n → ℂ) (hs : s ∈ W) (hi : ∀ i, (s i).re = 0) (_ : p s ≠ 0) :
      ‖h s‖ ≤ C * ‖p s‖ := by
    let x := fun i => (s i).im
    have hx : realSlice 0 x = s := imaginary s hi
    have : NeBot (𝓝[realSlice 0 ⁻¹' D] x) := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
    have ht : Tendsto (realSlice 0) (𝓝[realSlice 0 ⁻¹' D] x) (𝓝 s) :=
      hx ▸ (slice_analytic x).continuousAt.continuousWithinAt
    have hv := (hh.continuousOn.continuousAt (hW.mem_nhds hs)).tendsto.comp ht
    refine le_of_tendsto_of_tendsto hv.norm (tendsto_const_nhds.mul ((hp.tendsto s).comp ht).norm) ?_
    filter_upwards [ht.eventually (hW.eventually_mem hs), eventually_mem_nhdsWithin] with y hy hyd
    change ‖h (realSlice 0 y)‖ ≤ C * ‖p (realSlice 0 y)‖
    rw [he _ hy hyd, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb y hyd) (norm_nonneg _)
  obtain ⟨r, hr', c, hc, hpc⟩ :=
    exists_differentiableOn_mul_eq_of_norm_le_on_imaginary l hr hn hz hW hzw hh bound
  let N := ball z r ∩ W
  have hN : IsOpen N := isOpen_ball.inter hW
  have hcN : DifferentiableOn ℂ c N := hc.mono inter_subset_left
  refine ⟨N, hN, ⟨mem_ball_self hr', hzw⟩, c, hcN, ?_⟩
  have hpd : Dense {s | p s ≠ 0} := dense_setOf_prod_ne_zero l
    (fun k => by obtain ⟨x, hx⟩ := hn k; exact ⟨_, hx⟩) z
  have hcf : EqOn c f ((N ∩ D) ∩ {s | p s ≠ 0}) := by
    rintro s ⟨⟨⟨hs, hw⟩, hD⟩, hn'⟩
    exact mul_left_cancel₀ hn' ((hpc s hs).trans (he s hw hD))
  exact hcf.of_subset_closure (hcN.continuousOn.mono inter_subset_left)
    (hf.continuousOn.mono inter_subset_right) inter_subset_left
    (hpd.open_subset_closure_inter (hN.inter ho))

private theorem extension {ι : Type u} (l : ι → (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (hr : ∀ k (x : Fin n → ℝ), (l k (fun j => (x j : ℂ))).im = 0)
    (hn : ∀ k, ∃ x : Fin n → ℝ, l k (fun j => (x j : ℂ)) ≠ 0)
    {f : (Fin n → ℂ) → ℂ} (ho : IsOpen D) (hd : Dense (realSlice 0 ⁻¹' D))
    (hf : DifferentiableOn ℂ f D) (hp : HasRootHyperplanePoles l univ f D) {C : ℝ}
    (hb : ∀ x : Fin n → ℝ, realSlice 0 x ∈ D → ‖f (realSlice 0 x)‖ ≤ C) :
    D ∪ range (realSlice 0) ⊆ extensionDomain f D := by
  classical
  rintro z (hz|⟨x,rfl⟩)
  · exact ⟨D, ho, hz, f, hf, fun _ _ => rfl⟩
  let z := realSlice 0 x
  obtain ⟨S, m, W, _, hW, hzw, h, hh, he⟩ := hp n (LinearEquiv.refl ℂ _) z
  let L := fun k : Fin m × ↥S => l k.2
  apply scalar L (fun k => hr k.2) (fun k => hn k.2) ho hd hf hb
    (fun j => by simp [z, realSlice]) hW hzw hh
  intro s hs hsd
  rw [he s hs hsd]
  simp only [L, Fintype.prod_prod_type, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, LinearEquiv.refl_apply]
  rw [Finset.prod_coe_sort S (fun k => l k (s - z))]

end AxisRemovable

open AxisRemovable in
/-- The holomorphic extension from scalar coordinates coincides with the norm limit. -/
theorem axisRemovable : AxisRemovableStatement.{u,v} := by
  intro n ι l hr hn V _ _ _ F D ho hd hi hf hp C hb G
  let := FiniteDimensional.complete ℂ V
  let b := Module.finBasis ℂ V
  let L := fun i => (b.coord i).toContinuousLinearMap
  let f := fun i z => L i (F z)
  let g := fun i => maximalExtension (f i) D
  let H := fun z => ∑ i, g i z • b i
  have hdiff (i) : DifferentiableOn ℂ (f i) D :=
    mdifferentiableOn_iff_differentiableOn.mp (hf (L i))
  have he : EqOn H F D := by
    intro z hz
    have hgz (i) : g i z = f i z :=
      maximalExtension_eqOn hd ho (hdiff i) (fun _ _ => rfl) hz
    dsimp only [H]
    simp only [hgz]
    exact b.sum_repr (F z)
  have hA : AnalyticOnNhd ℂ H (D ∪ range (realSlice 0)) := by
    intro z hz
    apply Finset.analyticAt_fun_sum
    intro i _
    have hbound (x : Fin n → ℝ) (hx : realSlice 0 x ∈ D) :
        ‖f i (realSlice 0 x)‖ ≤ ‖L i‖ * C :=
      ((L i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _))
    have hs := extension l hr hn ho hi (hdiff i) (hp (L i)) hbound hz
    have hg : AnalyticAt ℂ (g i) z := analyticAt_of_differentiableOn isOpen_extensionDomain
      (differentiableOn_maximalExtension hd) hs
    exact hg.smul analyticAt_const
  have ht (z : Fin n → ℂ) (hc : ContinuousAt H z) : Tendsto F (𝓝[D] z) (𝓝 (H z)) := by
    refine Tendsto.congr' ?_ (hc.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [eventually_mem_nhdsWithin] with w hw using he hw
  have hlim (z : Fin n → ℂ) (hc : ContinuousAt H z) : G z = H z := by
    have : NeBot (𝓝[D] z) := mem_closure_iff_nhdsWithin_neBot.mp (hd z)
    exact (ht z hc).limUnder_eq
  have hg : AnalyticOnNhd ℂ G (D ∪ range (realSlice 0)) := by
    intro z hz
    apply (hA z hz).congr
    filter_upwards [(hA z hz).eventually_analyticAt] with w hw using (hlim w hw.continuousAt).symm
  have hgd : EqOn G F D := fun z hz =>
    (hlim z (hA z (.inl hz)).continuousAt).trans (he hz)
  have ha : AnalyticOnNhd ℝ (G ∘ realSlice 0) univ := by
    intro x _
    exact ((hg _ (.inr ⟨x, rfl⟩)).restrictScalars (𝕜 := ℝ)).comp (slice_analytic x)
  refine ⟨hgd, hg, ?_, ha, ?_⟩
  · intro z hz
    have hc := (hA z hz).continuousAt
    rw [hlim z hc]
    exact ht z hc
  · intro x
    have : NeBot (𝓝[realSlice 0 ⁻¹' D] x) := mem_closure_iff_nhdsWithin_neBot.mp (hi x)
    apply le_of_tendsto ((ha x (mem_univ _)).continuousAt.norm.tendsto.mono_left
      (nhdsWithin_le_nhds (s := realSlice 0 ⁻¹' D)))
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    change ‖G (realSlice 0 y)‖ ≤ C
    rw [hgd hy]
    exact hb y hy

end Langlands.Stabilization.Local.WeightedReal
