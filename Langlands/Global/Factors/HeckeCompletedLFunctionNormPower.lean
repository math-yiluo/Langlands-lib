import Langlands.Global.Factors.HeckeCompletedLFunctionReciprocal
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# The completed L-function of a power of the idele norm at `s = 1`

Let `χ = ‖·‖^k` with `k ≥ 1` and let `Λ` be its completed L-function
(`HeckeCharacter.IsCompletedLFunction`). Near `s = 1`, `Λ` agrees, wherever it is holomorphic,
with a function holomorphic at `1` whose value there is a positive real number
(`HeckeCharacter.IsCompletedLFunction.exists_pos_eq_of_eq_full_pow`). In Tate's normalization this
value is the completed Dedekind zeta function `ξ_K(1 + k)`.
-/

noncomputable section

universe u

namespace Langlands.Global

open NumberField IsDedekindDomain Filter Topology Set
open Langlands.Global.CompletionPadic HeckeFunctionalEquation
open scoped NNReal

/-- Complex powers of the positive reals determine the exponent. -/
theorem eq_of_forall_ofReal_cpow_eq {e f : ℂ}
    (h : ∀ t : ℝ, 0 < t → (t : ℂ) ^ e = (t : ℂ) ^ f) : e = f := by
  set s : ℝ := 1 / (‖e - f‖ + 1) with hs
  have hs0 : 0 < s := by positivity
  have hexp : ∀ g : ℂ, ((Real.exp s : ℝ) : ℂ) ^ g = Complex.exp (s * g) := by
    intro g
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos s).ne'),
      ← Complex.ofReal_log (Real.exp_pos s).le, Real.log_exp]
  have h1 := h (Real.exp s) (Real.exp_pos s)
  rw [hexp, hexp] at h1
  have h2 : Complex.exp (s * (e - f)) = 1 := by
    rw [mul_sub, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h2
  have hnorm : ‖(s : ℂ) * (e - f)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, hs]
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  have hm0 : m = 0 := by
    by_contra hm0
    have h3 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hm0
    have h4 : ‖(m : ℂ) * (2 * Real.pi * Complex.I)‖ = |(m : ℝ)| * (2 * Real.pi) := by
      rw [norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    rw [hm, h4] at hnorm
    nlinarith [Real.pi_gt_three]
  rw [hm0, Int.cast_zero, zero_mul, mul_eq_zero] at hm
  rcases hm with h | h
  · exact absurd h (by exact_mod_cast hs0.ne')
  · exact sub_eq_zero.mp h

/-- `Γ_ℝ` is positive at positive real arguments. -/
theorem Gammaℝ_ofReal_eq {x : ℝ} (hx : 0 < x) :
    ∃ y : ℝ, 0 < y ∧ Complex.Gammaℝ x = y := by
  refine ⟨Real.pi ^ (-x / 2) * Real.Gamma (x / 2),
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity)), ?_⟩
  rw [Complex.Gammaℝ_def, Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le,
    ← Complex.Gamma_ofReal]
  push_cast
  ring_nf

/-- `Γ_ℂ` is positive at positive real arguments. -/
theorem Gammaℂ_ofReal_eq {x : ℝ} (hx : 0 < x) :
    ∃ y : ℝ, 0 < y ∧ Complex.Gammaℂ x = y := by
  refine ⟨2 * (2 * Real.pi) ^ (-x) * Real.Gamma x,
    mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (by positivity) _))
      (Real.Gamma_pos_of_pos hx), ?_⟩
  rw [Complex.Gammaℂ_def, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_cpow (by positivity), ← Complex.Gamma_ofReal]
  push_cast
  ring_nf

variable {K : Type u} [Field K] [NumberField K]

/-- At a real place, a presentation of the archimedean component of `‖·‖^k` has exponent `k`. -/
theorem exponent_eq_of_isRealCharacterPresentation {χ : HeckeCharacter K} {k : ℕ}
    (hχ : ∀ x : Ideles K, ((χ.onIdeles x : ℂˣ) : ℂ) =
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ k)
    {v : InfinitePlace K} (hv : v.IsReal) {d : LocalFactor.Archimedean.RealCharacterData}
    (hd : IsRealCharacterPresentation hv (χ.infiniteComponent v) d) : d.exponent = k := by
  have hk : ((k : ℕ) : ℂ) = (k : ℂ) := rfl
  rw [← hk]
  refine eq_of_forall_ofReal_cpow_eq fun t ht => ?_
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
  let x : (InfiniteCompletion K v)ˣ := Units.map e.symm.toMonoidHom (Units.mk0 t ht.ne')
  have hx : Units.map (InfinitePlace.Completion.ringEquivRealOfIsReal hv).toMonoidHom x =
      Units.mk0 t ht.ne' := by
    ext
    simp [x, e]
  have hnorm : ‖x.val‖ = t := by
    have h := (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero
      (map_zero _) x.val
    have hval : InfinitePlace.Completion.extensionEmbeddingOfIsReal hv x.val = t := by
      change e (e.symm t) = t
      exact e.apply_symm_apply t
    rw [hval, Real.norm_eq_abs, abs_of_pos ht] at h
    exact h.symm
  have h1 := congrArg (fun z : ℂˣ => (z : ℂ)) (hd x)
  simp only [hx, d.character_eq] at h1
  change _ = ((χ.onIdeles (infiniteIdeleInclusion K v x) : ℂˣ) : ℂ) at h1
  rw [hχ, IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion, hnorm,
    show v.mult = 1 by simp [InfinitePlace.mult, hv], pow_one] at h1
  simp only [Units.val_mk0, abs_of_pos ht, div_self ht.ne', Complex.ofReal_one, one_pow,
    one_mul] at h1
  rw [h1, Complex.cpow_natCast]

/-- At a complex place, a presentation of the archimedean component of `‖·‖^k` has exponent
`k`. -/
theorem exponent_eq_of_isComplexCharacterPresentation {χ : HeckeCharacter K} {k : ℕ}
    (hχ : ∀ x : Ideles K, ((χ.onIdeles x : ℂˣ) : ℂ) =
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ k)
    {v : InfinitePlace K} (hv : v.IsComplex) {d : LocalFactor.Archimedean.ComplexCharacterData}
    (hd : IsComplexCharacterPresentation hv (χ.infiniteComponent v) d) : d.exponent = k := by
  have h2 : 2 * d.exponent = ((2 * k : ℕ) : ℂ) := by
    refine eq_of_forall_ofReal_cpow_eq fun t ht => ?_
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hv
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    let x : (InfiniteCompletion K v)ˣ := Units.map e.symm.toMonoidHom (Units.mk0 (t : ℂ) htc)
    have hx : Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).toMonoidHom x =
        Units.mk0 (t : ℂ) htc := by
      ext
      simp [x, e]
    have hnorm : ‖x.val‖ = t := by
      have h := (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
        (map_zero _) x.val
      have hval : InfinitePlace.Completion.extensionEmbedding v x.val = t := by
        change e (e.symm t) = t
        exact e.apply_symm_apply t
      rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at h
      exact h.symm
    have h1 := congrArg (fun z : ℂˣ => (z : ℂ)) (hd x)
    simp only [hx, d.character_eq] at h1
    change _ = ((χ.onIdeles (infiniteIdeleInclusion K v x) : ℂˣ) : ℂ) at h1
    rw [hχ, IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion, hnorm,
      show v.mult = 2 by simp [InfinitePlace.mult, InfinitePlace.not_isReal_iff_isComplex.mpr hv]] at h1
    simp only [Units.val_mk0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      div_self htc, one_zpow, one_mul] at h1
    rw [h1, Complex.cpow_natCast]
    push_cast
    ring
  have : (2 : ℂ) * d.exponent = 2 * k := by rw [h2]; push_cast; ring
  exact mul_left_cancel₀ two_ne_zero this

/-- A finite product of positive real numbers, as complex numbers. -/
theorem exists_pos_prod_ofReal {ι : Type*} [Fintype ι] {f : ι → ℂ}
    (hf : ∀ i, ∃ y : ℝ, 0 < y ∧ f i = y) : ∃ y : ℝ, 0 < y ∧ ∏ i, f i = y := by
  choose y hy using hf
  refine ⟨∏ i, y i, Finset.prod_pos fun i _ => (hy i).1, ?_⟩
  rw [Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => (hy i).2

namespace HeckeCharacter

open HeckeEulerProduct

/-- **The completed L-function of `‖·‖^k` at `1`.** Let `χ = ‖·‖^k` with `k ≥ 1` and let `Λ` be
a completed L-function of `χ`. Then near `s = 1`, wherever `Λ` is holomorphic, `Λ` agrees with a
function `G` holomorphic at `1` whose value `G 1` is a positive real number. -/
theorem IsCompletedLFunction.exists_pos_eq_of_eq_full_pow {χ : HeckeCharacter K} {Λ : ℂ → ℂ}
    (hΛ : χ.IsCompletedLFunction Λ) {k : ℕ} (hk : 1 ≤ k)
    (hχ : ∀ x : Ideles K, ((χ.onIdeles x : ℂˣ) : ℂ) =
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ k) :
    ∃ (G : ℂ → ℂ) (b : ℝ), AnalyticAt ℂ G 1 ∧ 0 < b ∧ G 1 = b ∧
      ∀ᶠ s in 𝓝 (1 : ℂ), AnalyticAt ℂ Λ s → Λ s = G s := by
  classical
  have hnorm : ∀ x : Ideles K,
      ‖((χ.onIdeles x : ℂˣ) : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ (k : ℝ) := by
    intro x
    rw [hχ x, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (NNReal.coe_nonneg _), Real.rpow_natCast]
  have hβ := norm_finiteComponent_uniformizer_of_norm_onIdeles hnorm
  obtain ⟨hmer, σ₀, dR, dC, hR, hC, hprod⟩ := hΛ
  set D : ℂ → ℂ := fun s ↦
    (∏ v, (dR v).lFactor.denominator s) * ∏ v, (dC v).lFactor.denominator s with hDdef
  have hD : Differentiable ℂ D := by
    refine Differentiable.mul ?_ ?_
    · simpa [Finset.prod_fn] using
        Differentiable.finsetProd (fun v _ ↦ (dR v).lFactor.entire)
    · simpa [Finset.prod_fn] using
        Differentiable.finsetProd (fun v _ ↦ (dC v).lFactor.entire)
  set β : ℝ := (k : ℝ) with hβdef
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
  -- `Λ D Q = 1` on the half-plane, at the points where `Λ` is holomorphic.
  have hid : ∀ s : ℂ, s ∈ H → AnalyticAt ℂ Λ s → Λ s * (D s * inverseEulerProduct χ s) = 1 := by
    set F : ℂ → ℂ := fun s ↦ Λ s * (D s * inverseEulerProduct χ s) - 1
    have hF : MeromorphicOn F H := fun s hs ↦
      ((hmer s (mem_univ s)).mul (hG s hs).meromorphicAt).sub (MeromorphicAt.const 1 s)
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
  -- The archimedean factor at `1` is a positive real number.
  have hD1 : ∃ d : ℝ, 0 < d ∧ D 1 = d := by
    have hRpos : ∀ v, ∃ y : ℝ, 0 < y ∧ (dR v).lFactor.denominator 1 = y := by
      intro v
      have he := exponent_eq_of_isRealCharacterPresentation hχ v.2 (hR v)
      obtain ⟨y, hy, hGy⟩ := Gammaℝ_ofReal_eq
        (x := 1 + k + ((dR v).parity.val : ℝ)) (by positivity)
      refine ⟨y⁻¹, inv_pos.mpr hy, ?_⟩
      change (Complex.Gammaℝ (1 + ((dR v).exponent + ((dR v).parity.val : ℂ))))⁻¹ = _
      rw [he, Complex.ofReal_inv, ← hGy]
      push_cast
      ring_nf
    have hCpos : ∀ v, ∃ y : ℝ, 0 < y ∧ (dC v).lFactor.denominator 1 = y := by
      intro v
      have he := exponent_eq_of_isComplexCharacterPresentation hχ v.2 (hC v)
      obtain ⟨y, hy, hGy⟩ := Gammaℂ_ofReal_eq
        (x := 1 + k + ((dC v).weight.natAbs : ℝ) / 2) (by positivity)
      refine ⟨y⁻¹, inv_pos.mpr hy, ?_⟩
      change (Complex.Gammaℂ (1 + ((dC v).exponent + ((dC v).weight.natAbs : ℂ) / 2)))⁻¹ = _
      rw [he, Complex.ofReal_inv, ← hGy]
      push_cast
      ring_nf
    obtain ⟨a, ha, hae⟩ := exists_pos_prod_ofReal hRpos
    obtain ⟨b, hb, hbe⟩ := exists_pos_prod_ofReal hCpos
    exact ⟨a * b, mul_pos ha hb, by rw [Complex.ofReal_mul, ← hae, ← hbe]⟩
  -- The reciprocal Euler product at `1` is a positive real number.
  have h1H : (1 : ℂ) ∈ H := by
    change 1 < β + (1 : ℂ).re
    simp only [Complex.one_re, hβdef]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hQ1 : ∃ q : ℝ, 0 < q ∧ inverseEulerProduct χ 1 = q := by
    have hfac : ∀ v : FinitePlace K, ∃ f : ℝ, 0 ≤ f ∧ 1 - coeff χ v 1 = f := by
      intro v
      have hN : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
        exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
      have hN0 : (0 : ℝ) < Ideal.absNorm v.asIdeal := by linarith
      have hval : ((χ.finiteComponent v (LocalFactor.PadicAbelian.uniformizerUnit
          (topologicalData v)) : ℂˣ) : ℂ) = ((((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ k : ℝ) : ℂ) := by
        have := hχ (finiteIdeleInclusion K v
          (LocalFactor.PadicAbelian.uniformizerUnit (topologicalData v)))
        rw [IdeleAbsoluteValue.coe_full_finiteIdeleInclusion, norm_uniformizerUnit] at this
        rw [Complex.ofReal_pow]
        exact this
      have hsv : LocalFactor.PadicAbelian.spectralVariable (topologicalData v) 1 =
          (((Ideal.absNorm v.asIdeal : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [LocalFactor.PadicAbelian.spectralVariable, residueCardinality_eq,
          show (-1 : ℂ) * ((Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) : ℝ) : ℂ) =
            ((-Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hN0]
      set a : ℝ := ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ k * (Ideal.absNorm v.asIdeal : ℝ)⁻¹
      have ha1 : a ≤ 1 := by
        have h1 : (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN.le
        have h0 : 0 ≤ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by positivity
        calc a ≤ 1 * 1 := mul_le_mul (pow_le_one₀ h0 h1) h1 h0 zero_le_one
          _ = 1 := one_mul 1
      unfold coeff
      split_ifs
      · refine ⟨1 - a, by linarith, ?_⟩
        rw [hval, hsv]
        simp only [a]
        push_cast
        ring
      · exact ⟨1, zero_le_one, by simp⟩
    choose f hf0 hfe using hfac
    have hp := hasProd_one_sub_coeff hβ h1H
    have hpart : ∀ S : Finset (FinitePlace K), ∏ v ∈ S, (1 - coeff χ v 1) = ((∏ v ∈ S, f v : ℝ) : ℂ) := by
      intro S
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun v _ => hfe v
    have him : (inverseEulerProduct χ 1).im = 0 := by
      refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hp) ?_
      refine tendsto_const_nhds.congr fun S => ?_
      simp only [Function.comp_apply, hpart, Complex.ofReal_im]
    have hre : 0 ≤ (inverseEulerProduct χ 1).re := by
      refine ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp hp) fun S => ?_
      simp only [Function.comp_apply, hpart, Complex.ofReal_re]
      exact Finset.prod_nonneg fun v _ => hf0 v
    have hne := inverseEulerProduct_ne_zero hβ h1H
    have heq : inverseEulerProduct χ 1 = ((inverseEulerProduct χ 1).re : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    refine ⟨(inverseEulerProduct χ 1).re, lt_of_le_of_ne hre ?_, heq⟩
    intro h0
    apply hne
    rw [heq, ← h0, Complex.ofReal_zero]
  obtain ⟨d, hd0, hd1⟩ := hD1
  obtain ⟨q, hq0, hq1⟩ := hQ1
  have hDQ1 : D 1 * inverseEulerProduct χ 1 ≠ 0 := by
    rw [hd1, hq1, ← Complex.ofReal_mul]
    exact_mod_cast (mul_pos hd0 hq0).ne'
  refine ⟨fun s ↦ (D s * inverseEulerProduct χ s)⁻¹, (d * q)⁻¹, (hG 1 h1H).inv hDQ1,
    inv_pos.mpr (mul_pos hd0 hq0), ?_, ?_⟩
  · simp only
    rw [hd1, hq1]
    push_cast
    rfl
  · filter_upwards [hHo.mem_nhds h1H] with s hs hΛs
    exact eq_inv_of_mul_eq_one_left (hid s hs hΛs)

end HeckeCharacter

end Langlands.Global
