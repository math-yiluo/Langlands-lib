import Langlands.Stabilization.Local.WeightedReal.RayWeight

/-! # Regularity detected by projection of the leading coefficient -/

noncomputable section

open Filter Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter.BanachWeight
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

namespace RayWeight

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} {ξ : StrongDual ℝ a}
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The chamber denominator is homogeneous of degree the number of simple roots. -/
private theorem scale (S : Finset E) (t : ℝ) :
    theta a S (t • ξ) = (t : ℂ) ^ Fintype.card (simpleRoots a S) * theta a S ξ := by
  unfold theta thetaOf
  simp only [smul_apply, smul_eq_mul, Complex.ofReal_mul]
  simp_rw [mul_left_comm Complex.I (t : ℂ)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_left_comm]

/-- A regular line approaches zero through the common nonvanishing locus. -/
private theorem line (hξ : ξ ∈ regular R a) :
    Tendsto (fun t : ℝ => t • ξ) (𝓝[≠] 0) (𝓝[regular R a] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Continuous (fun t : ℝ => t • ξ) := by fun_prop
    simpa only [zero_smul] using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    intro S hS
    rw [scale]
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht)) (hξ S hS)

/-- The chamber sum on a line is meromorphic at zero. -/
private theorem meromorphic {c : Finset E → ℝ → V}
    (hc : ∀ S ∈ parabolics R a, MeromorphicAt (c S) 0) : MeromorphicAt (rayAction R a ξ c) 0 := by
  unfold rayAction
  apply MeromorphicAt.fun_sum
  intro S hS
  have hθ : AnalyticAt ℝ (fun t : ℝ => theta a S (t • ξ)) 0 := by
    simp_rw [scale]
    exact ((Complex.ofRealCLM.analyticAt 0).pow _).mul analyticAt_const
  exact hθ.meromorphicAt.inv.smul (hc S hS)

/-- If the order were negative, the leading coefficient would be killed by all
projections since the projected values have finite limits. -/
private theorem order_nonneg {I : Type w} {H : I → Type z} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, NormedSpace ℂ (H i)] (ℓ : ∀ i, V →L[ℂ] H i)
    (sep : ∀ y, (∀ i, ℓ i y = 0) → y = 0) (v : ∀ i, H i)
    {f : ℝ → V} (hf : MeromorphicAt f 0)
    (ht : ∀ i, Tendsto (fun t => ℓ i (f t)) (𝓝[≠] 0) (𝓝 (v i))) :
    0 ≤ meromorphicOrderAt f 0 := by
  by_contra! hneg
  cases ho : meromorphicOrderAt f 0 with
  | top => simp [ho] at hneg
  | coe n =>
    obtain ⟨g, hg, hne, he⟩ := (meromorphicOrderAt_eq_int_iff hf).mp ho
    have hn : n < 0 := by simpa [ho] using hneg
    have hp : Tendsto (fun t : ℝ => t ^ (-n)) (𝓝[≠] 0) (𝓝 0) := by
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hn.le)
      have hm0 : m ≠ 0 := by omega
      have h0 : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [hm, zpow_natCast, zero_pow hm0] using h0.pow m
    apply hne
    apply sep
    intro i
    have ht' : Tendsto (fun t => ℓ i (g t)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h := hp.smul (ht i)
      rw [zero_smul] at h
      apply h.congr'
      filter_upwards [he, self_mem_nhdsWithin] with t he' hne'
      change t ≠ 0 at hne'
      change t ^ (-n) • (ℓ i).restrictScalars ℝ (f t) = (ℓ i).restrictScalars ℝ (g t)
      rw [he', sub_zero, map_smul, zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ hne')]
    exact tendsto_nhds_unique (((ℓ i).continuous.continuousAt.comp hg.continuousAt).continuousWithinAt.tendsto) ht'

end RayWeight

open RayWeight

/-- The analytic continuation at zero yields the vector in the graph. -/
theorem rayWeight : RayWeightStatement.{u,v,w,z} := by
  intro E _ _ _ R a ξ hξ V _ _ D W I H _ _ ℓ M B graph hM x c hc hproj
  have sep (y : V) (hy : ∀ i, ℓ i y = 0) : y = 0 := by
    obtain ⟨hz, he⟩ := (graph 0 y).mpr (fun i => by rw [hy, map_zero, map_zero])
    exact he.symm.trans (map_zero W)
  have ht (i : I) : Tendsto (fun t => ℓ i (rayAction R a ξ c t)) (𝓝[≠] 0) (𝓝 (M i (ℓ i x))) := by
    have hev : Continuous (fun A : H i →L[ℂ] H i => A (ℓ i x)) := continuous_id.clm_apply continuous_const
    apply ((hev.tendsto _).comp ((hM i).comp (line hξ))).congr'
    filter_upwards [hproj i] with t ht
    change (weightedSum R a (B i) (t • ξ)) (ℓ i x) = _
    rw [weightedSum, sum_apply, rayAction, map_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [map_smul, ht S hS, smul_apply]
  have hm : MeromorphicAt (rayAction R a ξ c) 0 := meromorphic hc
  obtain ⟨g, hg, he⟩ := hm.meromorphicOrderAt_nonneg_iff.mp
    (order_nonneg ℓ sep (fun i => M i (ℓ i x)) hm ht)
  have hlim : Tendsto (rayAction R a ξ c) (𝓝[≠] 0) (𝓝 (g 0)) :=
    hg.continuousAt.continuousWithinAt.tendsto.congr' he.symm
  obtain ⟨hx, hw⟩ := (graph x (g 0)).mpr (fun i =>
    tendsto_nhds_unique (((ℓ i).continuous.tendsto _).comp hlim) (ht i))
  exact ⟨hx, g, hg, he, hw.symm, hw.symm ▸ hlim⟩

end Langlands.Stabilization.Local.WeightedReal
