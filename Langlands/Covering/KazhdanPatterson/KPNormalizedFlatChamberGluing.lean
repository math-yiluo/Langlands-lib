import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatStarReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing

/-! # Extension of the completed-factor identity through the dominant chamber -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set Langlands.GeneralLinear NormalizedIntertwiningOperator
open scoped Affine _root_.Topology

/-- For a function holomorphic in the dominant chamber, a holomorphic value
on the normalization strip satisfies the continuation condition if the
completed-factor identity holds near one point of the chamber. -/
def KPNormalizedFlatChamberGluingStatement : Prop :=
  ∀ {r : ℕ} (n : ℕ) (l : Fin r → ℝ) (w : Equiv.Perm (Fin r))
    (Λ Λ' : Fin r → Fin r → ℂ → ℂ) (J h : (Fin r → ℂ) → ℂ),
    (∀ p ∈ permutationInversions r w, MeromorphicOn (Λ p.1 p.2) univ) →
    (∀ p ∈ permutationInversions r w, MeromorphicOn (Λ' p.1 p.2) univ) →
    DifferentiableOn ℂ J (kpEisensteinConvergenceSet l) →
    DifferentiableOn ℂ h {ν | ∀ k m : Fin r, k < m →
      (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} →
    (∃ ν₀ ∈ kpEisensteinConvergenceSet l, ∀ᶠ ν in 𝓝 ν₀,
      (∏ p ∈ permutationInversions r w, Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) * J ν =
        (∏ p ∈ permutationInversions r w, Λ' p.1 p.2 (1 - n * (ν p.1 - ν p.2))) * h ν) →
    HasKPNormalizedFlatIntertwiningContinuation n l w Λ Λ' J

theorem kpNormalizedFlatChamberGluing : KPNormalizedFlatChamberGluingStatement := by
  intro r n l w Λ Λ' J h hΛ hΛ' hJ hh heq
  refine ⟨h, hh, ?_⟩
  intro ν hν hreg
  obtain ⟨ν₀, hν₀, h₀⟩ := heq
  let C := kpEisensteinConvergenceSet l
  let L : ℂ →ᵃ[ℝ] (Fin r → ℂ) :=
    ⟨fun z => z • (ν - ν₀) + ν₀,
      ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (ν - ν₀)).restrictScalars ℝ,
      fun z t => by
        change (t + z) • (ν - ν₀) + ν₀ = t • (ν - ν₀) + (z • (ν - ν₀) + ν₀)
        rw [add_smul, add_assoc]⟩
  have hL : Differentiable ℂ (fun z => L z) := by
    change Differentiable ℂ (fun z : ℂ => z • (ν - ν₀) + ν₀)
    fun_prop
  have hL₀ : L 0 = ν₀ := by change (0 : ℂ) • (ν - ν₀) + ν₀ = _; simp
  have hL₁ : L 1 = ν := by change (1 : ℂ) • (ν - ν₀) + ν₀ = _; simp
  let U := L ⁻¹' C
  have hUo : IsOpen U := (isOpen_kpEisensteinConvergenceSet l).preimage hL.continuous
  have hUc : IsPreconnected U := ((convex_kpEisensteinConvergenceSet l).affine_preimage L).isPreconnected
  have hU₀ : (0 : ℂ) ∈ U := by change L 0 ∈ C; rwa [hL₀]
  have hU₁ : (1 : ℂ) ∈ U := by change L 1 ∈ C; rwa [hL₁]
  have hm : MapsTo L U C := fun _ hz => hz
  have hJ' : AnalyticOnNhd ℂ (fun z => J (L z)) U :=
    (hJ.comp hL.differentiableOn hm).analyticOnNhd hUo
  have hh' : AnalyticOnNhd ℂ (fun z => h (L z)) U :=
    ((hh.mono (fun _ hz => mem_strip_of_dominant n hz)).comp
      hL.differentiableOn hm).analyticOnNhd hUo
  let plus (p : Fin r × Fin r) (z : ℂ) := 1 + n * (L z p.1 - L z p.2)
  let minus (p : Fin r × Fin r) (z : ℂ) := 1 - n * (L z p.1 - L z p.2)
  have hplus (p : Fin r × Fin r) : AnalyticOnNhd ℂ (plus p) U := by
    have hd : Differentiable ℂ (plus p) :=
      (differentiable_const 1).add ((differentiable_const (n : ℂ)).mul
        (((differentiable_apply p.1).comp hL).sub ((differentiable_apply p.2).comp hL)))
    exact hd.differentiableOn.analyticOnNhd hUo
  have hminus (p : Fin r × Fin r) : AnalyticOnNhd ℂ (minus p) U := by
    have hd : Differentiable ℂ (minus p) :=
      (differentiable_const 1).sub ((differentiable_const (n : ℂ)).mul
        (((differentiable_apply p.1).comp hL).sub ((differentiable_apply p.2).comp hL)))
    exact hd.differentiableOn.analyticOnNhd hUo
  let P (z : ℂ) := ∏ p ∈ permutationInversions r w, Λ p.1 p.2 (plus p z)
  let Q (z : ℂ) := ∏ p ∈ permutationInversions r w, Λ' p.1 p.2 (minus p z)
  let F (z : ℂ) := P z * J (L z) - Q z * h (L z)
  have hPm : MeromorphicOn P U := MeromorphicOn.fun_prod fun p hp =>
    (hΛ p hp).comp_analyticOnNhd (hplus p) (mapsTo_univ _ _)
  have hQm : MeromorphicOn Q U := MeromorphicOn.fun_prod fun p hp =>
    (hΛ' p hp).comp_analyticOnNhd (hminus p) (mapsTo_univ _ _)
  have hF : MeromorphicOn F U := fun z hz =>
    ((hPm z hz).mul (hJ' z hz).meromorphicAt).sub ((hQm z hz).mul (hh' z hz).meromorphicAt)
  have htop₀ : meromorphicOrderAt F 0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hlim : Tendsto L (𝓝[≠] (0 : ℂ)) (𝓝 ν₀) :=
      hL₀ ▸ ((hL.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [hlim.eventually h₀] with z hz
    exact sub_eq_zero.mpr hz
  have htop₁ := hF.meromorphicOrderAt_eq_top_of_isPreconnected hUc hU₀ hU₁ htop₀
  have hP₁ : AnalyticAt ℂ P 1 := Finset.analyticAt_fun_prod _ fun p hp =>
    ((hreg p hp).1).comp_of_eq (hplus p 1 hU₁) (by simp [plus, hL₁])
  have hQ₁ : AnalyticAt ℂ Q 1 := Finset.analyticAt_fun_prod _ fun p hp =>
    ((hreg p hp).2).comp_of_eq (hminus p 1 hU₁) (by simp [minus, hL₁])
  have hc : ContinuousAt F 1 := ((hP₁.mul (hJ' 1 hU₁)).sub (hQ₁.mul (hh' 1 hU₁))).continuousAt
  have hzero : F 1 = 0 := tendsto_nhds_unique hc.continuousWithinAt.tendsto
    (tendsto_const_nhds.congr' ((meromorphicOrderAt_eq_top_iff.mp htop₁).mono fun _ hz => hz.symm))
  simpa only [F, P, Q, plus, minus, hL₁] using sub_eq_zero.mp hzero

end Langlands.KazhdanPatterson
