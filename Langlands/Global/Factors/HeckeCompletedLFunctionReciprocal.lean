import Langlands.Global.Factors.HeckeCompletedLFunction
import Langlands.Global.Factors.HeckeEulerProduct
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Meromorphic.Order

/-!
# The reciprocal of a completed Hecke L-function near the edge of absolute convergence

Let `χ` be a Hecke character with `‖χ_v(ϖ_v)‖ = N(v)^(-β)` at every finite place, and let `Λ`
be its completed L-function (`HeckeCharacter.IsCompletedLFunction`). On the half-plane
`1 < β + Re s` the reciprocal `Q(s) = ∏_v (1 - χ_v(ϖ_v) N(v)^(-s))` of the finite Euler product
is holomorphic and nonzero, and `Λ s · D s · Q s = 1` wherever `Λ` is holomorphic, where `D` is
the entire product of the denominators of the archimedean factors. Hence `1/Λ` agrees with a
holomorphic function on that half-plane. If `χ` is the idele norm itself (`β = 1`), `1/Λ` also
agrees with a holomorphic function near `s = 0`, on the boundary of the half-plane: `Λ` does not
vanish at `0`, because `|Λ(t) D(t)| ≥ 1` for small real `t > 0`.
-/

noncomputable section

universe u

namespace Langlands.Global

open NumberField IsDedekindDomain Filter Topology Set
open Langlands.Global.CompletionPadic
open scoped NNReal

variable {K : Type u} [Field K] [NumberField K]

namespace HeckeEulerProduct

/-- The reciprocal `Q(s) = ∏_v (1 - χ_v(ϖ_v) N(v)^(-s))` of the finite Euler product of `χ`,
the factor of a ramified place being `1`. -/
def inverseEulerProduct (χ : HeckeCharacter K) (s : ℂ) : ℂ :=
  ∏' v : FinitePlace K, (1 - coeff χ v s)

theorem differentiable_coeff (χ : HeckeCharacter K) (v : FinitePlace K) :
    Differentiable ℂ (coeff χ v) := by
  unfold coeff LocalFactor.PadicAbelian.spectralVariable
  split_ifs
  · fun_prop
  · fun_prop

section Exponent

variable {χ : HeckeCharacter K} {β : ℝ}
  (hβ : ∀ v : FinitePlace K,
    ‖((χ.finiteComponent v (LocalFactor.PadicAbelian.uniformizerUnit (topologicalData v)) :
        ℂˣ) : ℂ)‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-β))
include hβ

theorem summable_norm_coeff {s : ℂ} (hs : 1 < β + s.re) :
    Summable fun v : FinitePlace K ↦ ‖coeff χ v s‖ :=
  (summable_absNorm_rpow hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun v ↦ norm_coeff_le χ hβ v s)

theorem hasProd_one_sub_coeff {s : ℂ} (hs : 1 < β + s.re) :
    HasProd (fun v : FinitePlace K ↦ 1 - coeff χ v s) (inverseEulerProduct χ s) := by
  have hsum : Summable fun v : FinitePlace K ↦ ‖-coeff χ v s‖ := by
    simpa using summable_norm_coeff hβ hs
  have h := (multipliable_one_add_of_summable hsum).hasProd
  simp only [← sub_eq_add_neg] at h
  exact h

theorem inverseEulerProduct_ne_zero {s : ℂ} (hs : 1 < β + s.re) :
    inverseEulerProduct χ s ≠ 0 := by
  have hsum : Summable fun v : FinitePlace K ↦ ‖-coeff χ v s‖ := by
    simpa using summable_norm_coeff hβ hs
  have hne : ∀ v : FinitePlace K, 1 + -coeff χ v s ≠ 0 := by
    intro v h
    have h1 : coeff χ v s = 1 := by linear_combination -h
    have hlt := (norm_coeff_le χ hβ v s).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
        (by linarith : -(β + s.re) < 0))
    rw [h1, norm_one] at hlt
    exact lt_irrefl _ hlt
  have h := tprod_one_add_ne_zero_of_summable hne hsum
  simp only [← sub_eq_add_neg] at h
  exact h

/-- On the half-plane `1 < β + Re s` the finite Euler product converges to `Q(s)⁻¹`. -/
theorem hasProd_lFactor {s : ℂ} (hs : 1 < β + s.re) :
    HasProd (fun v : FinitePlace K ↦
        LocalFactor.PadicAbelian.lFactor (topologicalData v) (χ.finiteComponent v) s)
      (inverseEulerProduct χ s)⁻¹ := by
  simpa only [lFactor_eq] using
    (hasProd_one_sub_coeff hβ hs).inv₀ (inverseEulerProduct_ne_zero hβ hs)

/-- `Q` is holomorphic on the half-plane `1 < β + Re s`. -/
theorem differentiableOn_inverseEulerProduct :
    DifferentiableOn ℂ (inverseEulerProduct χ) {s : ℂ | 1 < β + s.re} := by
  intro s₀ hs₀
  change 1 < β + s₀.re at hs₀
  set σ₁ : ℝ := (1 - β + s₀.re) / 2
  have hσ₁ : 1 < β + σ₁ := by simp only [σ₁]; linarith
  have hV : IsOpen {s : ℂ | σ₁ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hs₀V : s₀ ∈ {s : ℂ | σ₁ < s.re} := by
    change σ₁ < s₀.re
    simp only [σ₁]
    linarith
  have hloc : HasProdLocallyUniformlyOn (fun v s ↦ 1 + -coeff χ v s)
      (fun s ↦ ∏' v, (1 + -coeff χ v s)) {s : ℂ | σ₁ < s.re} := by
    refine (summable_absNorm_rpow hσ₁).hasProdLocallyUniformlyOn_one_add hV
      (Eventually.of_forall fun v s hs ↦ ?_)
      (fun v ↦ (differentiable_coeff χ v).neg.continuous.continuousOn)
    have hN : 1 ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le
    rw [norm_neg]
    refine (norm_coeff_le χ hβ v s).trans (Real.rpow_le_rpow_of_exponent_le hN ?_)
    change σ₁ < s.re at hs
    linarith
  have hdiff : DifferentiableOn ℂ (fun s ↦ ∏' v, (1 + -coeff χ v s)) {s : ℂ | σ₁ < s.re} :=
    hloc.differentiableOn (Eventually.of_forall fun t ↦ by
      simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun v _ ↦
        ((differentiable_const 1).add (differentiable_coeff χ v).neg).differentiableOn)) hV
  have heq : (fun s ↦ ∏' v, (1 + -coeff χ v s)) = inverseEulerProduct χ := by
    funext s
    simp [inverseEulerProduct, sub_eq_add_neg]
  rw [heq] at hdiff
  exact (hdiff.differentiableAt (hV.mem_nhds hs₀V)).differentiableWithinAt

end Exponent

/-- If `‖χ x‖ = ‖x‖^k` for every idele `x`, then `‖χ_v(ϖ_v)‖ = N(v)^(-k)` at every finite
place. -/
theorem norm_finiteComponent_uniformizer_of_norm_onIdeles {χ : HeckeCharacter K} {k : ℝ}
    (hχ : ∀ x : Ideles K,
      ‖((χ.onIdeles x : ℂˣ) : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ k)
    (v : FinitePlace K) :
    ‖((χ.finiteComponent v (LocalFactor.PadicAbelian.uniformizerUnit (topologicalData v)) :
        ℂˣ) : ℂ)‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := by
  have hN : (0 : ℝ) ≤ Ideal.absNorm v.asIdeal := Nat.cast_nonneg _
  have h := hχ (finiteIdeleInclusion K v
    (LocalFactor.PadicAbelian.uniformizerUnit (topologicalData v)))
  rw [IdeleAbsoluteValue.coe_full_finiteIdeleInclusion, norm_uniformizerUnit,
    Real.inv_rpow hN, ← Real.rpow_neg hN] at h
  exact h

end HeckeEulerProduct

namespace HeckeCharacter

open HeckeEulerProduct

/-- On the half-plane `1 < β + Re s`, `Λ s · D s · Q s = 1` at every point where `Λ` is
holomorphic, for an entire function `D` (the product of the denominators of the archimedean
factors). -/
theorem IsCompletedLFunction.exists_mul_mul_eq_one {χ : HeckeCharacter K} {Λ : ℂ → ℂ}
    (hΛ : χ.IsCompletedLFunction Λ) {β : ℝ}
    (hβ : ∀ v : FinitePlace K,
      ‖((χ.finiteComponent v (LocalFactor.PadicAbelian.uniformizerUnit (topologicalData v)) :
          ℂˣ) : ℂ)‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-β)) :
    ∃ D : ℂ → ℂ, Differentiable ℂ D ∧
      ∀ s : ℂ, 1 < β + s.re → AnalyticAt ℂ Λ s → Λ s * (D s * inverseEulerProduct χ s) = 1 := by
  classical
  obtain ⟨hmer, σ₀, dR, dC, -, -, hprod⟩ := hΛ
  set D : ℂ → ℂ := fun s ↦
    (∏ v, (dR v).lFactor.denominator s) * ∏ v, (dC v).lFactor.denominator s with hDdef
  have hD : Differentiable ℂ D := by
    refine Differentiable.mul ?_ ?_
    · simpa [Finset.prod_fn] using
        Differentiable.finsetProd (fun v _ ↦ (dR v).lFactor.entire)
    · simpa [Finset.prod_fn] using
        Differentiable.finsetProd (fun v _ ↦ (dC v).lFactor.entire)
  refine ⟨D, hD, ?_⟩
  set H : Set ℂ := {s : ℂ | 1 < β + s.re}
  have hHo : IsOpen H := isOpen_lt continuous_const (continuous_const.add Complex.continuous_re)
  have hHc : IsPreconnected H := by
    have hHeq : H = {s : ℂ | 1 - β < s.re} := by
      ext s
      simp only [H, mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    rw [hHeq]
    exact (convex_halfSpace_re_gt (1 - β)).isPreconnected
  have hG : AnalyticOnNhd ℂ (fun s ↦ D s * inverseEulerProduct χ s) H :=
    ((hD.differentiableOn.mul (differentiableOn_inverseEulerProduct hβ))).analyticOnNhd hHo
  set F : ℂ → ℂ := fun s ↦ Λ s * (D s * inverseEulerProduct χ s) - 1
  have hF : MeromorphicOn F H := fun s hs ↦
    ((hmer s (mem_univ s)).mul (hG s hs).meromorphicAt).sub (MeromorphicAt.const 1 s)
  -- `F` vanishes on a right half-plane.
  set σ₁ : ℝ := max σ₀ (1 - β)
  have hzero : ∀ s : ℂ, σ₁ < s.re → F s = 0 := by
    intro s hs
    have hs₀ : σ₀ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have hsβ : 1 < β + s.re := by
      have := lt_of_le_of_lt (le_max_right σ₀ (1 - β)) hs
      linarith
    have h1 := hprod s hs₀
    have h2 := hasProd_lFactor hβ hsβ
    have hQ := inverseEulerProduct_ne_zero hβ hsβ
    have h3 : Λ s * D s = (inverseEulerProduct χ s)⁻¹ := h1.unique h2
    simp only [F]
    rw [← mul_assoc, h3, inv_mul_cancel₀ hQ, sub_self]
  set s₁ : ℂ := ((σ₁ + 1 : ℝ) : ℂ)
  have hs₁ : σ₁ < s₁.re := by simp [s₁]
  have hs₁H : s₁ ∈ H := by
    change 1 < β + s₁.re
    have := lt_of_le_of_lt (le_max_right σ₀ (1 - β)) hs₁
    linarith
  have htop₁ : meromorphicOrderAt F s₁ = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hW : IsOpen {s : ℂ | σ₁ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [nhdsWithin_le_nhds (hW.mem_nhds hs₁)] with s hs
    exact hzero s hs
  intro s hs hΛs
  have htop : meromorphicOrderAt F s = ⊤ :=
    hF.meromorphicOrderAt_eq_top_of_isPreconnected hHc hs₁H hs htop₁
  have hFs : AnalyticAt ℂ F s := (hΛs.mul (hG s hs)).sub analyticAt_const
  have hlim₁ : Tendsto F (𝓝[≠] s) (𝓝 (F s)) :=
    hFs.continuousAt.continuousWithinAt.tendsto
  have hlim₂ : Tendsto F (𝓝[≠] s) (𝓝 0) :=
    tendsto_const_nhds.congr' ((meromorphicOrderAt_eq_top_iff.mp htop).mono fun z hz ↦ hz.symm)
  have : F s = 0 := tendsto_nhds_unique hlim₁ hlim₂
  simp only [F] at this
  linear_combination this

/-- On the half-plane `1 < β + Re s`, the reciprocal of `Λ` agrees with a holomorphic function
wherever `Λ` is holomorphic. -/
theorem IsCompletedLFunction.exists_analyticAt_inv_eq {χ : HeckeCharacter K} {Λ : ℂ → ℂ}
    (hΛ : χ.IsCompletedLFunction Λ) {β : ℝ}
    (hβ : ∀ v : FinitePlace K,
      ‖((χ.finiteComponent v (LocalFactor.PadicAbelian.uniformizerUnit (topologicalData v)) :
          ℂˣ) : ℂ)‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-β))
    {s₀ : ℂ} (hs₀ : 1 < β + s₀.re) :
    ∃ c : ℂ → ℂ, AnalyticAt ℂ c s₀ ∧ ∀ᶠ s in 𝓝 s₀, AnalyticAt ℂ Λ s → c s = (Λ s)⁻¹ := by
  obtain ⟨D, hD, hid⟩ := hΛ.exists_mul_mul_eq_one hβ
  have hHo : IsOpen {s : ℂ | 1 < β + s.re} :=
    isOpen_lt continuous_const (continuous_const.add Complex.continuous_re)
  refine ⟨fun s ↦ D s * inverseEulerProduct χ s, ?_, ?_⟩
  · exact ((hD.differentiableOn.mul (differentiableOn_inverseEulerProduct hβ)).analyticOnNhd
      hHo) s₀ hs₀
  · filter_upwards [hHo.mem_nhds hs₀] with s hs hΛs
    exact (inv_eq_of_mul_eq_one_right (hid s hs hΛs)).symm

/-- If `χ` is the idele norm, the reciprocal of its completed L-function `Λ` agrees near `0`
with a holomorphic function wherever `Λ` is holomorphic. -/
theorem IsCompletedLFunction.exists_analyticAt_inv_eq_of_eq_norm {χ : HeckeCharacter K}
    {Λ : ℂ → ℂ} (hΛ : χ.IsCompletedLFunction Λ)
    (hχ : ∀ x : Ideles K,
      ((χ.onIdeles x : ℂˣ) : ℂ) = (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)) :
    ∃ c : ℂ → ℂ, AnalyticAt ℂ c 0 ∧ ∀ᶠ s in 𝓝 0, AnalyticAt ℂ Λ s → c s = (Λ s)⁻¹ := by
  have hmer : MeromorphicAt Λ 0 := hΛ.1 0 (mem_univ 0)
  have hnorm : ∀ x : Ideles K,
      ‖((χ.onIdeles x : ℂˣ) : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ (1 : ℝ) := by
    intro x
    rw [hχ x, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one,
      abs_of_nonneg (NNReal.coe_nonneg _)]
  have hβ := norm_finiteComponent_uniformizer_of_norm_onIdeles hnorm
  obtain ⟨D, hD, hid⟩ := hΛ.exists_mul_mul_eq_one hβ
  -- On the positive real axis every factor `1 - χ_v(ϖ_v) N(v)^(-t)` lies in `[0, 1]`.
  have hfactor : ∀ (t : ℝ), 0 < t → ∀ v : FinitePlace K, ‖1 - coeff χ v (t : ℂ)‖ ≤ 1 := by
    intro t ht v
    have hN : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    have hval : ((χ.finiteComponent v (LocalFactor.PadicAbelian.uniformizerUnit
        (topologicalData v)) : ℂˣ) : ℂ) = (((Ideal.absNorm v.asIdeal : ℝ)⁻¹ : ℝ) : ℂ) := by
      have := hχ (finiteIdeleInclusion K v
        (LocalFactor.PadicAbelian.uniformizerUnit (topologicalData v)))
      rw [IdeleAbsoluteValue.coe_full_finiteIdeleInclusion, norm_uniformizerUnit] at this
      exact this
    have hsv : LocalFactor.PadicAbelian.spectralVariable (topologicalData v) (t : ℂ) =
        ((Real.exp (-t * Real.log (Ideal.absNorm v.asIdeal : ℝ)) : ℝ) : ℂ) := by
      rw [LocalFactor.PadicAbelian.spectralVariable, residueCardinality_eq, Complex.ofReal_exp]
      push_cast
      ring_nf
    set a : ℝ :=
      (Ideal.absNorm v.asIdeal : ℝ)⁻¹ * Real.exp (-t * Real.log (Ideal.absNorm v.asIdeal : ℝ))
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := by
      have h1 : (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN.le
      have h2 : Real.exp (-t * Real.log (Ideal.absNorm v.asIdeal : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := Real.log_pos hN
        nlinarith
      calc a ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    unfold coeff
    split_ifs
    · rw [hval, hsv, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · simp
  have hQ : ∀ t : ℝ, 0 < t → ‖inverseEulerProduct χ (t : ℂ)‖ ≤ 1 := by
    intro t ht
    have hsβ : 1 < 1 + ((t : ℂ)).re := by simp [ht]
    have hp := hasProd_one_sub_coeff hβ hsβ
    refine le_of_tendsto' ((continuous_norm.tendsto _).comp hp) fun S ↦ ?_
    simp only [Function.comp_apply]
    refine (Finset.norm_prod_le _ _).trans ?_
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ hfactor t ht v)
  -- `Λ` does not vanish at `0`.
  have hord : meromorphicOrderAt Λ 0 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hlim : Tendsto (fun s ↦ Λ s * D s) (𝓝[≠] 0) (𝓝 0) := by
      have := (tendsto_zero_of_meromorphicOrderAt_pos hpos).mul
        (hD.continuous.continuousAt.continuousWithinAt.tendsto : Tendsto D (𝓝[≠] (0 : ℂ)) _)
      simpa using this
    have hreal : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (Complex.continuous_ofReal.tendsto 0)
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt (show (0 : ℝ) < t from ht))
    have hlimR := hlim.comp hreal
    have han : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), AnalyticAt ℂ Λ (t : ℂ) :=
      hreal.eventually hmer.eventually_analyticAt
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖Λ t * D t‖ < 1 := by
      have := hlimR.eventually (Metric.ball_mem_nhds (0 : ℂ) one_pos)
      filter_upwards [this] with t ht
      simpa [dist_zero_right] using ht
    have hbig : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 1 ≤ ‖Λ t * D t‖ := by
      filter_upwards [han, self_mem_nhdsWithin] with t hΛt ht
      have ht' : (0 : ℝ) < t := ht
      have hsβ : 1 < 1 + ((t : ℂ)).re := by simp [ht']
      have h1 := hid (t : ℂ) hsβ hΛt
      have h2 : ‖Λ t * D t‖ * ‖inverseEulerProduct χ (t : ℂ)‖ = 1 := by
        rw [← norm_mul, mul_assoc, h1, norm_one]
      have h3 := hQ t ht'
      nlinarith [norm_nonneg (Λ t * D t), norm_nonneg (inverseEulerProduct χ (t : ℂ))]
    obtain ⟨t, ht1, ht2⟩ := (hsmall.and hbig).exists
    linarith
  have hinv : 0 ≤ meromorphicOrderAt Λ⁻¹ 0 := by
    rw [meromorphicOrderAt_inv]
    cases h : meromorphicOrderAt Λ 0 with
    | top => rw [h] at hord; exact absurd hord (by simp)
    | coe m =>
      rw [h] at hord
      have hm : m ≤ 0 := by exact_mod_cast hord
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg]
      exact_mod_cast (neg_nonneg.mpr hm)
  obtain ⟨g, hg, hgeq⟩ := hmer.inv.meromorphicOrderAt_nonneg_iff.mp hinv
  refine ⟨g, hg, ?_⟩
  have hev : ∀ᶠ s in 𝓝 (0 : ℂ), s ≠ 0 → (Λ s)⁻¹ = g s :=
    eventually_nhdsWithin_iff.mp (hgeq.mono fun z hz ↦ by simpa using hz)
  filter_upwards [hev] with s hs hΛs
  by_cases hs0 : s = 0
  · subst hs0
    have h0 : meromorphicOrderAt Λ 0 = 0 := le_antisymm hord hΛs.meromorphicOrderAt_nonneg
    have hne : Λ 0 ≠ 0 := by
      intro hz
      have hpos : 0 < meromorphicOrderAt Λ 0 := by
        rw [hΛs.meromorphicOrderAt_eq]
        have : analyticOrderAt Λ 0 ≠ 0 := by
          rw [Ne, hΛs.analyticOrderAt_eq_zero]
          exact not_not.mpr hz
        cases h : analyticOrderAt Λ 0 with
        | top => simp
        | coe m =>
          rw [h] at this
          have hm : 0 < m := Nat.pos_of_ne_zero (by exact_mod_cast this)
          simp only [ENat.map_natCast]
          exact_mod_cast hm
      rw [h0] at hpos
      exact lt_irrefl _ hpos
    have hlim₁ : Tendsto (fun s ↦ (Λ s)⁻¹) (𝓝[≠] 0) (𝓝 (Λ 0)⁻¹) :=
      (hΛs.continuousAt.inv₀ hne).continuousWithinAt.tendsto
    have hlim₂ : Tendsto (fun s ↦ (Λ s)⁻¹) (𝓝[≠] 0) (𝓝 (g 0)) :=
      hg.continuousAt.continuousWithinAt.tendsto.congr'
        (hgeq.mono fun z hz ↦ by simpa using hz.symm)
    exact (tendsto_nhds_unique hlim₁ hlim₂).symm
  · exact (hs hs0).symm

end HeckeCharacter

end Langlands.Global
