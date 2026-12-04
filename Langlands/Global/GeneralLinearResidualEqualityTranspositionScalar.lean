import Langlands.Global.GeneralLinearResidualRankOneSign

/-! # The completed scalar of a transposition at equal parameters -/

noncomputable section

open Filter Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairPoles (HasSimplePoleProfile)

private theorem rankOneNormalizingScalar_eventuallyEq
    {L ε : ℂ → ℂ} (hL : Meromorphic L) (hε : Meromorphic ε) (x : ℂ) :
    rankOneNormalizingScalar L ε =ᶠ[𝓝[≠] x] fun z => L z / (L (z + 1) * ε z) := by
  have hg : Meromorphic (fun z : ℂ => L (z + 1)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hL
  exact (hL.fun_div (hg.fun_mul hε)).meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
    (mem_univ x)

private theorem tendsto_nhdsNE_of_injective {f : ℂ → ℂ} (hf : Function.Injective f)
    {x : ℂ} (hfx : ContinuousAt f x) :
    Tendsto f (𝓝[≠] x) (𝓝[≠] f x) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact hfx.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun h => hz (hf h)

/-- The two completed functional equations give reciprocal normalizing
scalars at opposite arguments where both scalars are regular. -/
theorem rankOneNormalizingScalar_mul_opposite
    {L L' ε ε' : ℂ → ℂ} (hL : Meromorphic L) (hL' : Meromorphic L')
    (hε : ∀ s, AnalyticAt ℂ ε s ∧ ε s ≠ 0) (hε' : ∀ s, AnalyticAt ℂ ε' s ∧ ε' s ≠ 0)
    (hFE : ∀ᶠ s in codiscrete ℂ, L s = ε s * L' (1 - s))
    (hFE' : ∀ᶠ s in codiscrete ℂ, L' s = ε' s * L (1 - s))
    {x : ℂ} (h₁ : AnalyticAt ℂ (rankOneNormalizingScalar L ε) x)
    (h₂ : AnalyticAt ℂ (rankOneNormalizingScalar L' ε') (-x))
    (hL₀ : meromorphicOrderAt L (x + 1) ≠ ⊤)
    (hL₀' : meromorphicOrderAt L' (1 - x) ≠ ⊤) :
    rankOneNormalizingScalar L ε x * rankOneNormalizingScalar L' ε' (-x) = 1 := by
  have hn : Tendsto (fun z : ℂ => -z) (𝓝[≠] x) (𝓝[≠] (-x)) :=
    tendsto_nhdsNE_of_injective neg_injective continuous_neg.continuousAt
  have ha : Tendsto (fun z : ℂ => z + 1) (𝓝[≠] x) (𝓝[≠] (x + 1)) :=
    tendsto_nhdsNE_of_injective (f := fun z : ℂ => z + 1) (fun a b h => add_right_cancel h)
      (continuous_id.add continuous_const).continuousAt
  have hb : Tendsto (fun z : ℂ => 1 - z) (𝓝[≠] x) (𝓝[≠] (1 - x)) :=
    tendsto_nhdsNE_of_injective (f := fun z : ℂ => 1 - z) (fun a b h => sub_right_inj.mp h)
      (continuous_const.sub continuous_id).continuousAt
  have hnonzero := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hL (x + 1))).mp hL₀
  have hnonzero' := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hL' (1 - x))).mp hL₀'
  have hEq : (fun z => rankOneNormalizingScalar L ε z * rankOneNormalizingScalar L' ε' (-z))
      =ᶠ[𝓝[≠] x] fun _ => 1 := by
    filter_upwards [rankOneNormalizingScalar_eventuallyEq hL (fun z => (hε z).1.meromorphicAt) x,
      (rankOneNormalizingScalar_eventuallyEq hL' (fun z => (hε' z).1.meromorphicAt) (-x)).comp_tendsto hn,
      hFE.filter_mono (nhdsNE_le_codiscrete x),
      hn.eventually (hFE'.filter_mono (nhdsNE_le_codiscrete (-x))),
      ha.eventually hnonzero, hb.eventually hnonzero'] with z hr hr' he he' hz hz'
    have hr₂ : rankOneNormalizingScalar L' ε' (-z) =
        L' (-z) / (L' (1 - z) * ε' (-z)) := by simpa [sub_eq_add_neg, add_comm] using hr'
    have he₂ : L' (-z) = ε' (-z) * L (z + 1) := by simpa [sub_eq_add_neg, add_comm] using he'
    calc
      rankOneNormalizingScalar L ε z * rankOneNormalizingScalar L' ε' (-z) =
          (ε z * L' (1 - z) / (L (z + 1) * ε z)) *
          (ε' (-z) * L (z + 1) / (L' (1 - z) * ε' (-z))) := by
        rw [hr, hr₂, he₂, he]
      _ = 1 := by field_simp [hz, hz', (hε z).2, (hε' (-z)).2]
  have hC : ContinuousAt (fun z => rankOneNormalizingScalar L ε z *
      rankOneNormalizingScalar L' ε' (-z)) x :=
    h₁.continuousAt.mul (h₂.continuousAt.comp (f := fun z : ℂ => -z) continuous_neg.continuousAt)
  exact (hC.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp hEq |>.eq_of_nhds

/-- The scalar of the transposition of two equal coordinates has its
self-pair factor at zero and, for each intermediate coordinate, a pair
of factors in opposite directions. The latter products are one, so
the whole scalar is `-1`. -/
theorem transpositionScalar_eq_neg_one_of_eq {I B : Type*}
    (u : I → B) (s : I → ℂ) (r : B → B → ℂ → ℂ)
    {i j : I} (hU : u i = u j) (hs : s i = s j) (S : Finset I)
    (hSelf : r (u i) (u i) 0 = -1)
    (hOpp : ∀ k ∈ S, r (u i) (u k) (s i - s k) * r (u k) (u i) (-(s i - s k)) = 1) :
    r (u i) (u j) (s i - s j) *
      (∏ k ∈ S, r (u i) (u k) (s i - s k) * r (u k) (u j) (s k - s j)) = -1 := by
  have hHead : r (u i) (u j) (s i - s j) = -1 := by rw [← hU, ← hs, sub_self, hSelf]
  have hProd : (∏ k ∈ S, r (u i) (u k) (s i - s k) * r (u k) (u j) (s k - s j)) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    rw [← hU, ← hs, ← neg_sub (s i) (s k)]
    exact hOpp k hk
  rw [hHead, hProd, mul_one]

end Langlands.Global.GeneralLinearResidual
