import Langlands.Endoscopy.Weighted.LogCharts
import Langlands.Endoscopy.Weighted.LogIntegralsProof
import Langlands.Endoscopy.Weighted.UnitParabolicProof
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! # Polynomial chart estimates and the realization of the unit -/

noncomputable section
open Filter Topology MeasureTheory
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v r

section Polynomial

variable {F : Type r} [NontriviallyNormedField F] {σ : Type*}

/-- On a set of coordinatewise bounded points a polynomial is bounded and
Lipschitz for the coordinatewise distance. -/
theorem eval_bound_lipschitz (R : ℝ) (hR : 0 ≤ R) (f : MvPolynomial σ F) :
    ∃ N M : ℝ, 0 ≤ N ∧ 0 ≤ M ∧ ∀ u w : σ → F, (∀ i, ‖u i‖ ≤ R) → (∀ i, ‖w i‖ ≤ R) →
      ‖MvPolynomial.eval u f‖ ≤ N ∧ ∀ δ : ℝ, (∀ i, ‖u i - w i‖ ≤ δ) →
        ‖MvPolynomial.eval u f - MvPolynomial.eval w f‖ ≤ M * δ := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact ⟨‖a‖, 0, norm_nonneg _, le_rfl, fun u w _ _ =>
      ⟨by simp, fun δ _ => by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨N₁, M₁, hN₁, hM₁, h₁⟩ := hp
    obtain ⟨N₂, M₂, hN₂, hM₂, h₂⟩ := hq
    refine ⟨N₁ + N₂, M₁ + M₂, add_nonneg hN₁ hN₂, add_nonneg hM₁ hM₂,
      fun u w hu hw => ⟨?_, fun δ hδ => ?_⟩⟩
    · rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (h₁ u w hu hw).1 (h₂ u w hu hw).1)
    · rw [map_add, map_add]
      calc ‖MvPolynomial.eval u p + MvPolynomial.eval u q -
            (MvPolynomial.eval w p + MvPolynomial.eval w q)‖
          = ‖(MvPolynomial.eval u p - MvPolynomial.eval w p) +
              (MvPolynomial.eval u q - MvPolynomial.eval w q)‖ := by
            congr 1; ring
        _ ≤ ‖MvPolynomial.eval u p - MvPolynomial.eval w p‖ +
              ‖MvPolynomial.eval u q - MvPolynomial.eval w q‖ := norm_add_le _ _
        _ ≤ M₁ * δ + M₂ * δ :=
            add_le_add ((h₁ u w hu hw).2 δ hδ) ((h₂ u w hu hw).2 δ hδ)
        _ = (M₁ + M₂) * δ := by ring
  | mul_X p i hp =>
    obtain ⟨N, M, hN, hM, h⟩ := hp
    refine ⟨N * R, M * R + N, mul_nonneg hN hR, add_nonneg (mul_nonneg hM hR) hN,
      fun u w hu hw => ⟨?_, fun δ hδ => ?_⟩⟩
    · rw [map_mul, MvPolynomial.eval_X, norm_mul]
      exact mul_le_mul (h u w hu hw).1 (hu i) (norm_nonneg _) hN
    · rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
      have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ i)
      calc ‖MvPolynomial.eval u p * u i - MvPolynomial.eval w p * w i‖
          = ‖(MvPolynomial.eval u p - MvPolynomial.eval w p) * u i +
              MvPolynomial.eval w p * (u i - w i)‖ := by
            congr 1; ring
        _ ≤ ‖MvPolynomial.eval u p - MvPolynomial.eval w p‖ * ‖u i‖ +
              ‖MvPolynomial.eval w p‖ * ‖u i - w i‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul]
        _ ≤ (M * δ) * R + N * δ :=
            add_le_add
              (mul_le_mul ((h u w hu hw).2 δ hδ) (hu i) (norm_nonneg _)
                (mul_nonneg hM hδ0))
              (mul_le_mul (h w u hw hu).1 (hδ i) (norm_nonneg _) hN)
        _ = (M * R + N) * δ := by ring

end Polynomial

namespace LogChart

variable {F : Type r} [NontriviallyNormedField F] [MeasurableSpace F] {D : ℕ}
variable (L : LogChart F D)

/-- Substituting the parameter into the coefficients and then evaluating at
the integration variable evaluates at the concatenated point. -/
theorem eval_bind_elim (z : L.J → F) (x : L.ι → F) (p : MvPolynomial (L.J ⊕ L.ι) F) :
    MvPolynomial.eval x
        (MvPolynomial.bind₁ (Sum.elim (MvPolynomial.C ∘ z) MvPolynomial.X) p) =
      MvPolynomial.eval (Sum.elim z x) p := by
  have h : (fun i => MvPolynomial.eval x
      (Sum.elim (MvPolynomial.C ∘ z) MvPolynomial.X i)) = Sum.elim z x := by
    funext i
    cases i <;> simp
  change MvPolynomial.eval₂Hom (RingHom.id F) x _ = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  change MvPolynomial.eval (fun i => MvPolynomial.eval x _) p = _
  rw [h]

/-- A common bound and Lipschitz constant for the vector polynomials, for
parameters within distance one of `b` and points of the compact set. -/
theorem vector_bound_lipschitz (b : L.J → F) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ z : L.J → F, ‖z - b‖ ≤ 1 → ∀ x ∈ L.K, ∀ ω,
      ‖L.vector z ω x‖ ≤ N ∧ ‖L.vector z ω x - L.vector b ω x‖ ≤ N * ‖z - b‖ := by
  obtain ⟨RK, hRK⟩ := isBounded_iff_forall_norm_le.mp L.compact.isBounded
  set R := max (‖b‖ + 1) RK with hRdef
  have hR : 0 ≤ R := le_max_of_le_left (by positivity)
  choose N M hN hM h using fun p : L.Ω × L.κ => eval_bound_lipschitz R hR (L.P p.1 p.2)
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : L.Ω × L.κ => max (N p) (M p)
  refine ⟨max B 0, le_max_right _ _, fun z hz x hx ω => ?_⟩
  have hu : ∀ i, ‖Sum.elim z x i‖ ≤ R := by
    rintro (j | i)
    · have : ‖z‖ ≤ ‖b‖ + 1 := by
        calc ‖z‖ = ‖b + (z - b)‖ := by rw [add_sub_cancel]
          _ ≤ ‖b‖ + ‖z - b‖ := norm_add_le _ _
          _ ≤ ‖b‖ + 1 := by linarith
      exact (norm_le_pi_norm z j).trans (this.trans (le_max_left _ _))
    · exact (norm_le_pi_norm x i).trans ((hRK x hx).trans (le_max_right _ _))
  have hw : ∀ i, ‖Sum.elim b x i‖ ≤ R := by
    rintro (j | i)
    · exact (norm_le_pi_norm b j).trans ((le_add_of_nonneg_right zero_le_one).trans
        (le_max_left _ _))
    · exact (norm_le_pi_norm x i).trans ((hRK x hx).trans (le_max_right _ _))
  have hd : ∀ i, ‖Sum.elim z x i - Sum.elim b x i‖ ≤ ‖z - b‖ := by
    rintro (j | i)
    · simpa using norm_le_pi_norm (z - b) j
    · simp
  have hNB : ∀ k, N (ω, k) ≤ max B 0 :=
    fun k => (le_max_left _ _).trans ((hB (ω, k)).trans (le_max_left _ _))
  have hMB : ∀ k, M (ω, k) ≤ max B 0 :=
    fun k => (le_max_right _ _).trans ((hB (ω, k)).trans (le_max_left _ _))
  constructor
  · refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun k => ?_
    exact (h (ω, k) _ _ hu hw).1.trans (hNB k)
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _))).mpr
      fun k => ?_
    exact ((h (ω, k) _ _ hu hw).2 _ hd).trans
      (mul_le_mul_of_nonneg_right (hMB k) (norm_nonneg _))

end LogChart

/-- The chart bounds: a witnessing coordinate gives the polynomial minorant,
and the Lipschitz bound with the ultrametric inequality gives the alternative. -/
theorem logChartBounds : LogChartBoundsStatement.{r} := by
  intro F _ _ _ _ _ D L b hb
  obtain ⟨N, hN, hNL⟩ := L.vector_bound_lipschitz b
  obtain ⟨Bφ, hBφ⟩ := L.bounded
  choose y hyK k hyk using hb
  obtain ⟨m, hm, hmle⟩ : ∃ m : ℝ, 0 < m ∧ ∀ ω, m ≤ ‖L.vector b ω (y ω) (k ω)‖ := by
    cases isEmpty_or_nonempty L.Ω with
    | inl _ => exact ⟨1, one_pos, fun ω => isEmptyElim ω⟩
    | inr _ =>
      obtain ⟨ω₀, hω₀⟩ := Finite.exists_min fun ω => ‖L.vector b ω (y ω) (k ω)‖
      exact ⟨_, norm_pos_iff.mpr (hyk ω₀), hω₀⟩
  set B := max (max N Bφ) 1 with hBdef
  have hB0 : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hNB : N ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨m / 2, B, by positivity, hB0,
    fun x hx => (hBφ x hx).trans ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  have hball : ∀ᶠ z in 𝓝 b, ‖z - b‖ ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds b one_pos] with z hz
    simpa [dist_eq_norm] using hz
  have hsmall : ∀ᶠ z in 𝓝 b, N * ‖z - b‖ < m / 2 := by
    have ht : Tendsto (fun z : L.J → F => N * ‖z - b‖) (𝓝 b) (𝓝 0) := by
      have hc : Continuous fun z : L.J → F => N * ‖z - b‖ :=
        continuous_const.mul (continuous_id.sub continuous_const).norm
      simpa using hc.tendsto b
    exact (tendsto_order.1 ht).2 _ (by positivity)
  filter_upwards [hball, hsmall] with z hz1 hzm
  refine ⟨fun ω => ⟨?_, ?_⟩, fun x hx ω => ?_⟩
  · -- measurability of the norm of a polynomial vector
    have hcont : Continuous fun x : L.ι → F => Sum.elim z x := by
      refine continuous_pi fun i => ?_
      cases i with
      | inl j => exact continuous_const
      | inr i => exact continuous_apply i
    exact (continuous_norm.comp (continuous_pi fun k =>
      (MvPolynomial.continuous_eval (L.P ω k)).comp hcont)).measurable
  · refine ⟨MvPolynomial.bind₁ (Sum.elim (MvPolynomial.C ∘ z) MvPolynomial.X) (L.P ω (k ω)),
      L.degree z ω (k ω), ⟨y ω, hyK ω, ?_⟩, fun x hx => ⟨?_, (hNL z hz1 x hx ω).1.trans hNB⟩⟩
    · rw [L.eval_bind_elim]
      have h1 : ‖L.vector z ω (y ω) - L.vector b ω (y ω)‖ ≤ N * ‖z - b‖ :=
        (hNL z hz1 (y ω) (hyK ω) ω).2
      have h2 : ‖L.vector z ω (y ω) (k ω) - L.vector b ω (y ω) (k ω)‖ ≤
          ‖L.vector z ω (y ω) - L.vector b ω (y ω)‖ :=
        norm_le_pi_norm (L.vector z ω (y ω) - L.vector b ω (y ω)) (k ω)
      have h3 := norm_sub_norm_le (L.vector b ω (y ω) (k ω)) (L.vector z ω (y ω) (k ω))
      rw [norm_sub_rev] at h3
      have h4 := hmle ω
      change m / 2 ≤ ‖L.vector z ω (y ω) (k ω)‖
      linarith
    · rw [L.eval_bind_elim]
      exact norm_le_pi_norm (L.vector z ω x) (k ω)
  · by_cases heq : L.norms b ω x = L.norms z ω x
    · exact Or.inl heq
    · right
      have hne : ‖L.vector b ω x‖ ≠ ‖-L.vector z ω x‖ := by
        rw [norm_neg]; exact heq
      have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
      rw [← sub_eq_add_neg, norm_neg, norm_sub_rev] at hmax
      have hlip : ‖L.vector z ω x - L.vector b ω x‖ ≤ B * ‖z - b‖ :=
        (hNL z hz1 x hx ω).2.trans (mul_le_mul_of_nonneg_right hNB (norm_nonneg _))
      rw [hmax] at hlip
      exact ⟨(le_max_left _ _).trans hlip, (le_max_right _ _).trans hlip⟩

/-- The integral estimate follows from the chart bounds and the estimate for
integrals of products of logarithms, with the exponent of the latter. -/
theorem logChartEstimate_of (hI : LogIntegralEstimateStatement.{r})
    (hB : LogChartBoundsStatement.{r}) : LogChartEstimateStatement.{r} := by
  intro F _ _ _ _ _ D
  obtain ⟨e, he, hIe⟩ := hI F D
  refine ⟨e, he, fun L b hb => ?_⟩
  obtain ⟨c, B, hc, hB0, hφ, hev⟩ := hB F D L b hb
  obtain ⟨C, hC, hest⟩ := hIe L.ι L.Ω L.μ L.K L.compact c B hc hB0
  have hbmin := hev.self_of_nhds.1
  refine ⟨C * B ^ e, mul_pos hC (Real.rpow_pos_of_pos hB0 e), ?_⟩
  filter_upwards [hev] with z ⟨hz, halt⟩
  refine ⟨(hest L.absolute L.φ L.measurable hφ (L.norms z) hz).1, ?_⟩
  have h2 := (hest L.absolute L.φ L.measurable hφ (L.norms b) hbmin).2 (L.norms z)
    (B * ‖z - b‖) hz (by positivity) halt
  calc ‖L.value b - L.value z‖ ≤ C * (B * ‖z - b‖) ^ e := h2
    _ = C * B ^ e * ‖z - b‖ ^ e := by
      rw [Real.mul_rpow hB0.le (norm_nonneg _)]; ring

/-- A power bound at a point is preserved by finite linear combinations. -/
theorem holder_of_mem_span {X : Type*} [TopologicalSpace X] (x₀ : X) (d : X → ℝ) (e : ℝ)
    (s : Set (X → ℂ)) (hs : ∀ f ∈ s, ∃ C : ℝ, ∀ᶠ a in 𝓝 x₀, ‖f a - f x₀‖ ≤ C * d a ^ e) :
    ∀ g ∈ Submodule.span ℂ s, ∃ C : ℝ, ∀ᶠ a in 𝓝 x₀, ‖g a - g x₀‖ ≤ C * d a ^ e := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem f hf => exact hs f hf
  | zero => exact ⟨0, Eventually.of_forall fun a => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨C₁, h₁⟩ := hf
    obtain ⟨C₂, h₂⟩ := hg
    refine ⟨C₁ + C₂, ?_⟩
    filter_upwards [h₁, h₂] with a ha hb
    calc ‖(f + g) a - (f + g) x₀‖ = ‖(f a - f x₀) + (g a - g x₀)‖ := by
          simp only [Pi.add_apply]; congr 1; ring
      _ ≤ ‖f a - f x₀‖ + ‖g a - g x₀‖ := norm_add_le _ _
      _ ≤ C₁ * d a ^ e + C₂ * d a ^ e := add_le_add ha hb
      _ = (C₁ + C₂) * d a ^ e := by ring
  | smul c f _ hf =>
    obtain ⟨C, h⟩ := hf
    refine ⟨‖c‖ * C, ?_⟩
    filter_upwards [h] with a ha
    calc ‖(c • f) a - (c • f) x₀‖ = ‖c‖ * ‖f a - f x₀‖ := by
          simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul]
      _ ≤ ‖c‖ * (C * d a ^ e) := mul_le_mul_of_nonneg_left ha (norm_nonneg c)
      _ = ‖c‖ * C * d a ^ e := by ring

/-- At fixed degree, every finite combination of chart functions satisfies a
power bound at one with an exponent depending only on the field and the degree. -/
theorem chartFunctions_estimate (hE : LogChartEstimateStatement.{r}) (F : Type r)
    [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F] [IsUltrametricDist F]
    [ProperSpace F] {I : Type} [Fintype I] (d : Torus F I → ℝ) (hd0 : ∀ a, 0 ≤ d a)
    (hd : Tendsto d (𝓝 1) (𝓝 0)) (D : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ g ∈ Submodule.span ℂ (chartFunctions d D),
      ∃ C : ℝ, ∀ᶠ a in 𝓝 1, ‖g a - g 1‖ ≤ C * d a ^ e := by
  obtain ⟨e, he, hEe⟩ := hE F D
  refine ⟨e, he, holder_of_mem_span 1 d e _ ?_⟩
  rintro f ⟨L, b, hb, ⟨B, hB, hbd⟩, rfl⟩
  obtain ⟨C, hC, hz⟩ := hEe L (b 1) hb
  have hlim : Tendsto b (𝓝 1) (𝓝 (b 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun a => norm_nonneg _) hbd ?_
    simpa using hd.const_mul B
  refine ⟨C * B ^ e, ?_⟩
  filter_upwards [hlim.eventually hz, hbd] with a ha hba
  calc ‖(L.value ∘ b) a - (L.value ∘ b) 1‖ = ‖L.value (b 1) - L.value (b a)‖ :=
        norm_sub_rev _ _
    _ ≤ C * ‖b a - b 1‖ ^ e := ha.2
    _ ≤ C * (B * d a) ^ e :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hba he.le) hC.le
    _ = C * B ^ e * d a ^ e := by rw [Real.mul_rpow hB.le (hd0 a)]; ring

/-- The realization of the unit from the chart estimate and the unit descent. -/
theorem chartRealization_of (hE : LogChartEstimateStatement.{r})
    (hU : UnitDescentStatement.{u,v}) : ChartRealizationStatement.{u,v,r} := by
  intro F _ _ _ _ _ _ _ I _ S d hd hsep A W shift hrows hcharts hshift
  refine ⟨rfl, hU I S A W hrows, ?_, ?_⟩
  · intro γ hγ h
    obtain ⟨⟨D, g, hg, hgen⟩, hlim⟩ := hcharts γ hγ h
    obtain ⟨e, he, hH⟩ := chartFunctions_estimate hE F d hd.1 hd.2 D
    obtain ⟨C, hC⟩ := hH g hg
    have hne : (𝓝[{a : Torus F I | ∀ α ∈ S, LogGerm.eval α a ≠ 1}] (1 : Torus F I)).NeBot := by
      refine ⟨fun hbot => one_ne_zero (hsep 1 0 (Submodule.zero_mem _) ?_)⟩
      have h0 : ∀ᶠ a in 𝓝[{a : Torus F I | ∀ α ∈ S, LogGerm.eval α a ≠ 1}] (1 : Torus F I),
          (1 : ℂ) = 0 := by
        rw [hbot]; exact Filter.eventually_bot
      exact eventually_nhdsWithin_iff.mp h0
    have hgt : Tendsto g (𝓝 1) (𝓝 (g 1)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun a => norm_nonneg _) hC ?_
      have h0 : Tendsto (fun a => d a ^ e) (𝓝 1) (𝓝 0) := by
        simpa [Real.zero_rpow he.ne'] using hd.2.rpow_const (Or.inr he.le)
      simpa using h0.const_mul C
    have hdef : Tendsto (W.deformation shift γ h)
        (𝓝[{a : Torus F I | ∀ α ∈ S, LogGerm.eval α a ≠ 1}] 1) (𝓝 (g 1)) :=
      (hgt.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_iff.mpr (hgen.mono fun a ha hs => (ha hs).symm))
    have hval : (W.form h).r γ = g 1 := tendsto_nhds_unique hlim hdef
    refine ⟨e, max C 1, he, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
    filter_upwards [hC, hgen] with a ha hga hs
    rw [hval, hga hs, norm_sub_rev]
    exact ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hd.1 a) e))
  · intro a γ hγ
    exact (Submodule.span_le.mpr fun δ hδ => hshift a δ hδ :
      W.space ≤ W.space.comap (shift a)) hγ

/-- The chart bounds, the chart estimate and the realization of the unit. -/
theorem logCharts : LogChartsStatement.{u,v,r} :=
  ⟨logChartBounds, logChartEstimate_of logIntegrals.{r}.2 logChartBounds,
    chartRealization_of (logChartEstimate_of logIntegrals.{r}.2 logChartBounds) unitDescent⟩

end Langlands.Endoscopy.Weighted.Unramified
