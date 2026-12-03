import Langlands.Global.Factors.FiniteZetaProductComparison

/-! # Comparison of zeta products from right half-plane factorizations -/

noncomputable section

open Filter Topology
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Global.FunctionalEquationComparison

open Langlands.RankinSelberg
open Langlands.Global.RankinSelbergGlobal.EqualSemilocalReduction

universe u

/-- Suppose two global zeta equations have meromorphic continuations for their direct and
Fourier-dual integrals. On a right half-plane the two direct integrals share an exterior factor,
and the two dual integrals share a dual exterior factor. If one direct continuation is nonzero at
an analytic point, the two finite products of local zeta quotients are proportional on a large
real ray. -/
def ZetaHalfPlaneComparisonStatement : Prop :=
  ∀ (ι : Type u) (S : Finset ι) (q : ι → ℕ) (R R' R₁ R₁' : ι → RatFunc ℂ)
    (Z Zd Z₁ Zd₁ E Ed : ℂ → ℂ) (σ : ℝ) (a b : ℂ),
    (∀ i ∈ S, 1 < q i) → (∀ i ∈ S, R i ≠ 0 ∧ R₁ i ≠ 0) →
    Meromorphic Z → Meromorphic Zd → Meromorphic Z₁ → Meromorphic Zd₁ →
    (∃ z, AnalyticAt ℂ Z z ∧ Z z ≠ 0) → a ≠ 0 → b ≠ 0 →
    (∀ s : ℂ, σ < s.re →
      Z s = E s * finiteZetaProduct S q R s ∧ Z₁ s = E s * finiteZetaProduct S q R₁ s) →
    (∀ s : ℂ, σ < s.re →
      Zd s = Ed s * finiteZetaProduct S q R' s ∧ Zd₁ s = Ed s * finiteZetaProduct S q R₁' s) →
    MeromorphicEq Z (fun s => a * Zd (1 - s)) →
    MeromorphicEq Z₁ (fun s => b * Zd₁ (1 - s)) →
    ∀ᶠ t : ℝ in Filter.atTop,
      (∏ i ∈ S, (R' i).eval (RingHom.id ℂ) (spectralPoint (q i) (1 - (t : ℂ))) /
        (R i).eval (RingHom.id ℂ) (spectralPoint (q i) t)) =
      (b / a) * (∏ i ∈ S, (R₁' i).eval (RingHom.id ℂ) (spectralPoint (q i) (1 - (t : ℂ))) /
        (R₁ i).eval (RingHom.id ℂ) (spectralPoint (q i) t))

private theorem exists_commonMeromorphicFactor {Z Z₁ P P₁ E : ℂ → ℂ} (σ : ℝ)
    (hZ : NonzeroMeromorphic Z) (hZ₁ : Meromorphic Z₁)
    (hP : Meromorphic P) (hP₁ : Meromorphic P₁)
    (hfac : ∀ s : ℂ, σ < s.re → Z s = E s * P s ∧ Z₁ s = E s * P₁ s) :
    ∃ L, NonzeroMeromorphic L ∧ MeromorphicEq (fun s => L s * P s) Z ∧
      MeromorphicEq (fun s => L s * P₁ s) Z₁ := by
  let z₀ : ℂ := (σ : ℂ) + 1
  have hz₀ : σ < z₀.re := by simp [z₀]
  have hnear : ∀ᶠ s in 𝓝[≠] z₀, σ < s.re :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀)
  have hP₀ : meromorphicOrderAt P z₀ ≠ ⊤ := by
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hP z₀)]
    filter_upwards [hZ.eventually_ne_zero z₀, hnear] with s hs hσ
    intro hzero
    exact hs (by rw [(hfac s hσ).1, hzero, mul_zero])
  have hPn : NonzeroMeromorphic P := ⟨hP, fun z =>
    hP.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (Set.mem_univ z₀) (Set.mem_univ z) hP₀⟩
  have hcross : MeromorphicEq (fun s => Z s * P₁ s) (fun s => Z₁ s * P s) := by
    apply eq_on_halfplane_meromorphicEq (σ := σ) (hZ.1.fun_mul hP₁) (hZ₁.fun_mul hP)
    intro s hs
    rw [(hfac s hs).1, (hfac s hs).2]
    ring
  refine ⟨fun s => Z s / P s, nonzeroMeromorphic_of_eventually (hZ.1.fun_div hP) ?_, ?_, ?_⟩
  · intro z
    filter_upwards [hZ.eventually_ne_zero z, hPn.eventually_ne_zero z] with s hzs hps
    exact div_ne_zero hzs hps
  · intro z
    filter_upwards [hPn.eventually_ne_zero z] with s hs
    exact div_mul_cancel₀ _ hs
  · intro z
    filter_upwards [hPn.eventually_ne_zero z, hcross z] with s hs h
    change Z s * P₁ s = Z₁ s * P s at h
    rw [div_mul_eq_mul_div, h, mul_div_cancel_right₀ _ hs]

/-- Continue the common factors by taking meromorphic quotients, then cancel them in the two
reflected equations. -/
theorem zetaHalfPlaneComparison : ZetaHalfPlaneComparisonStatement.{u} := by
  intro ι S q R R' R₁ R₁' Z Zd Z₁ Zd₁ E Ed σ a b hq hR hZ hZd hZ₁ hZd₁ hnon ha hb
    hfac hfacd hfe hfe₁
  obtain ⟨z, hza, hz⟩ := hnon
  have hZn : NonzeroMeromorphic Z := nonzeroMeromorphic_of_eventually hZ
    (eventually_codiscrete_iff_forall_eventually_nhdsNE.mp
      (eventually_ne_zero_of_analyticAt hZ.meromorphicOn hza hz))
  have hreflection : MeromorphicEq (fun s => Z (1 - s)) (fun s => a * Zd s) := by
    simpa only [sub_sub_cancel] using hfe.reflect
  have hZdn : NonzeroMeromorphic Zd := nonzeroMeromorphic_of_eventually hZd fun w => by
    filter_upwards [hZn.reflect.eventually_ne_zero w, hreflection w] with s hs heq
    intro hzero
    exact hs (by rw [heq, hzero, mul_zero])
  have hprod (D : ι → RatFunc ℂ) : Meromorphic (finiteZetaProduct S q D) :=
    fun s => MeromorphicAt.fun_prod fun i hi =>
      meromorphicOn_ratEval ((Nat.zero_lt_one).trans (hq i hi)) (D i) s (Set.mem_univ s)
  obtain ⟨L, _, hL, hL₁⟩ :=
    exists_commonMeromorphicFactor σ hZn hZ₁ (hprod R) (hprod R₁) hfac
  obtain ⟨Ld, hLd₀, hLd, hLd₁⟩ :=
    exists_commonMeromorphicFactor σ hZdn hZd₁ (hprod R') (hprod R₁') hfacd
  refine finiteZetaProductComparison ι S q R R' R₁ R₁' L (fun s => Ld (1 - s)) a b
    hq hR hLd₀.reflect ha hb ?_ ?_
  · intro w
    filter_upwards [hL w, hfe w, hLd.reflect w] with s h hF hd
    rw [h, hF, ← hd, mul_assoc]
  · intro w
    filter_upwards [hL₁ w, hfe₁ w, hLd₁.reflect w] with s h hF hd
    rw [h, hF, ← hd, mul_assoc]

end Langlands.Global.FunctionalEquationComparison
