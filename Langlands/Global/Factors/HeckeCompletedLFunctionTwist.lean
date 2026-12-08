import Langlands.Global.Factors.HeckeCompletedLFunctionNormPower
import Langlands.Covering.KazhdanPatterson.KPPartialHeckeFactor

/-!
# Existence of completed Hecke L-functions and their shift under norm twists

Every Hecke character `χ` has a completed L-function in the sense of
`HeckeCharacter.IsCompletedLFunction` (`HeckeCharacter.exists_isCompletedLFunction`); it is read
off from Hecke's functional equation `heckeGlobalFunctionalEquation_proof`.

If `Λ` and `Λ'` are completed L-functions of `χ` and of the twist `χ ‖·‖^a`, then
`Λ' s = Λ (s + a)` at every `s` at which `Λ'` is holomorphic at `s` and `Λ` at `s + a`
(`HeckeCharacter.IsCompletedLFunction.eq_add_of_mul_normPower`). This is the identity
`L(χ‖·‖^a‖·‖^s) = L(χ‖·‖^{s+a})` of Tate's thesis.
-/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.Global

open NumberField Filter Set
open HeckeFunctionalEquation
open scoped NNReal _root_.Topology

/-! ### Archimedean factors of a twist by `|·|^a` -/

/-- Two presented real characters `η'` and `η = η' |·|^{-a}` have L-factor denominators related by
the shift `s ↦ s + a`. -/
theorem realCharacterData_lFactor_denominator_eq_of_twist
    {d d' : LocalFactor.Archimedean.RealCharacterData} {a : ℂ}
    (h : ∀ y : ℝˣ, (d'.character y : ℂ) = d.character y * ((|(y : ℝ)| : ℝ) : ℂ) ^ a) (s : ℂ) :
    d'.lFactor.denominator s = d.lFactor.denominator (s + a) := by
  have he : d'.exponent = d.exponent + a := by
    refine eq_of_forall_ofReal_cpow_eq fun t ht => ?_
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have h1 := h (Units.mk0 t ht.ne')
    rw [d'.character_eq, d.character_eq] at h1
    simp only [Units.val_mk0, abs_of_pos ht, div_self ht.ne', Complex.ofReal_one, one_pow,
      one_mul] at h1
    rw [h1, Complex.cpow_add _ _ htc]
  have hp : d'.parity = d.parity := by
    have h1 := h (-1)
    rw [d'.character_eq, d.character_eq] at h1
    simp only [Units.val_neg, Units.val_one, abs_neg, abs_one, div_one, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.one_cpow, mul_one] at h1
    have hpar : ∀ p : Fin 2, ((-1 : ℂ) ^ p.val = 1 ↔ p = 0) := by
      intro p
      fin_cases p <;> norm_num
    by_cases hd : d.parity = 0
    · rw [hd] at h1 ⊢
      exact (hpar _).mp (by simpa using h1)
    · have hd1 : d.parity = 1 := by omega
      rw [hd1] at h1 ⊢
      by_contra hne
      have hd'0 : d'.parity = 0 := by omega
      rw [hd'0] at h1
      norm_num at h1
  simp only [LocalFactor.Archimedean.RealCharacterData.lFactor,
    LocalFactor.Archimedean.realTateL, LocalFactor.ReciprocalEntire.shift, he, hp]
  congr 1
  ring

/-- Two presented complex characters `η'` and `η = η' ‖·‖_ℂ^{-a}` (`‖·‖_ℂ` the square of the
Euclidean norm) have L-factor denominators related by the shift `s ↦ s + a`. -/
theorem complexCharacterData_lFactor_denominator_eq_of_twist
    {d d' : LocalFactor.Archimedean.ComplexCharacterData} {a : ℂ}
    (h : ∀ z : ℂˣ, (d'.character z : ℂ) = d.character z * ((‖(z : ℂ)‖ : ℝ) : ℂ) ^ (2 * a))
    (s : ℂ) :
    d'.lFactor.denominator s = d.lFactor.denominator (s + a) := by
  have he : d'.exponent = d.exponent + a := by
    have h2 : 2 * d'.exponent = 2 * (d.exponent + a) := by
      refine eq_of_forall_ofReal_cpow_eq fun t ht => ?_
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      have h1 := h (Units.mk0 (t : ℂ) htc)
      rw [d'.character_eq, d.character_eq] at h1
      simp only [Units.val_mk0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_self htc,
        one_zpow, one_mul] at h1
      rw [h1, mul_add, Complex.cpow_add _ _ htc]
    exact mul_left_cancel₀ two_ne_zero h2
  have hw : d'.weight = d.weight := by
    by_contra hne
    have hl : d'.weight - d.weight ≠ 0 := sub_ne_zero.mpr hne
    set θ : ℝ := Real.pi / ((d'.weight - d.weight : ℤ) : ℝ) with hθ
    set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) with hz
    have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    have hzl : z ^ (d'.weight - d.weight) = -1 := by
      rw [hz, ← Complex.exp_int_mul]
      have hl' : ((d'.weight - d.weight : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hl
      have : ((d'.weight - d.weight : ℤ) : ℂ) * ((θ : ℂ) * Complex.I) =
          Real.pi * Complex.I := by
        rw [hθ]
        push_cast
        have hl'' : ((d'.weight : ℂ) - d.weight) ≠ 0 := by exact_mod_cast hl'
        field_simp
      rw [this, Complex.exp_pi_mul_I]
    have h1 := h (Units.mk0 z hz0)
    rw [d'.character_eq, d.character_eq] at h1
    simp only [Units.val_mk0, hz1, Complex.ofReal_one, div_one, Complex.one_cpow, mul_one] at h1
    have h0 : z ^ (d'.weight - d.weight) = 1 := by
      rw [zpow_sub₀ hz0, h1, div_self (zpow_ne_zero _ hz0)]
    rw [hzl] at h0
    norm_num at h0
  simp only [LocalFactor.Archimedean.ComplexCharacterData.lFactor,
    LocalFactor.Archimedean.complexTateL, LocalFactor.ReciprocalEntire.shift, he, hw]
  congr 1
  ring

namespace HeckeCharacter

variable {K : Type u} [Field K] [NumberField K]

/-- At a real place, presentations of the archimedean components of `χ` and of `χ ‖·‖^a` differ
by `|·|^a`. -/
theorem realCharacter_mul_normPower_of_isRealCharacterPresentation {χ : HeckeCharacter K} {a : ℂ}
    {v : InfinitePlace K} (hv : v.IsReal) {d d' : LocalFactor.Archimedean.RealCharacterData}
    (hd : IsRealCharacterPresentation hv (χ.infiniteComponent v) d)
    (hd' : IsRealCharacterPresentation hv ((χ * normPower K a).infiniteComponent v) d')
    (y : ℝˣ) : (d'.character y : ℂ) = d.character y * ((|(y : ℝ)| : ℝ) : ℂ) ^ a := by
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
  let x : (InfiniteCompletion K v)ˣ := Units.map e.symm.toMonoidHom y
  have hx : Units.map (InfinitePlace.Completion.ringEquivRealOfIsReal hv).toMonoidHom x = y := by
    ext
    simp [x, e]
  have hy0 : |(y : ℝ)| ≠ 0 := abs_ne_zero.mpr y.ne_zero
  have hnorm : ‖x.val‖ = |(y : ℝ)| := by
    have h := (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero
      (map_zero _) x.val
    have hval : InfinitePlace.Completion.extensionEmbeddingOfIsReal hv x.val = (y : ℝ) := by
      change e (e.symm y) = y
      exact e.apply_symm_apply _
    rw [hval, Real.norm_eq_abs] at h
    exact h.symm
  have h1 := congrArg (fun z : ℂˣ => (z : ℂ)) (hd' x)
  have h2 := congrArg (fun z : ℂˣ => (z : ℂ)) (hd x)
  simp only [hx] at h1 h2
  have hmul : (((χ * normPower K a).infiniteComponent v x : ℂˣ) : ℂ) =
      ((χ.infiniteComponent v x : ℂˣ) : ℂ) * (((normPower K a).infiniteComponent v x : ℂˣ) : ℂ) := by
    rw [← Units.val_mul]
    exact congrArg Units.val (DFunLike.congr_fun (infiniteComponent_mul χ (normPower K a) v) x)
  have hN : (((normPower K a).infiniteComponent v x : ℂˣ) : ℂ) = ((|(y : ℝ)| : ℝ) : ℂ) ^ a := by
    change ((normPower K a (ideleClassMap K (infiniteIdeleInclusion K v x)) : ℂˣ) : ℂ) = _
    rw [normPower_apply, IdeleAbsoluteValue.ideleClass_class,
      IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion, hnorm,
      show v.mult = 1 by simp [InfinitePlace.mult, hv], pow_one,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hy0), ← Complex.ofReal_log (abs_nonneg _)]
    congr 1
    ring
  rw [h1, h2, hmul, hN]

/-- At a complex place, presentations of the archimedean components of `χ` and of `χ ‖·‖^a`
differ by `‖·‖^{2a}`, `‖·‖` the Euclidean norm. -/
theorem complexCharacter_mul_normPower_of_isComplexCharacterPresentation {χ : HeckeCharacter K}
    {a : ℂ} {v : InfinitePlace K} (hv : v.IsComplex)
    {d d' : LocalFactor.Archimedean.ComplexCharacterData}
    (hd : IsComplexCharacterPresentation hv (χ.infiniteComponent v) d)
    (hd' : IsComplexCharacterPresentation hv ((χ * normPower K a).infiniteComponent v) d')
    (z : ℂˣ) : (d'.character z : ℂ) = d.character z * ((‖(z : ℂ)‖ : ℝ) : ℂ) ^ (2 * a) := by
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hv
  let x : (InfiniteCompletion K v)ˣ := Units.map e.symm.toMonoidHom z
  have hx : Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).toMonoidHom x =
      z := by
    ext
    simp [x, e]
  have hz0 : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr z.ne_zero
  have hnorm : ‖x.val‖ = ‖(z : ℂ)‖ := by
    have h := (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
      (map_zero _) x.val
    have hval : InfinitePlace.Completion.extensionEmbedding v x.val = (z : ℂ) := by
      change e (e.symm z) = z
      exact e.apply_symm_apply _
    rw [hval] at h
    exact h.symm
  have h1 := congrArg (fun w : ℂˣ => (w : ℂ)) (hd' x)
  have h2 := congrArg (fun w : ℂˣ => (w : ℂ)) (hd x)
  simp only [hx] at h1 h2
  have hmul : (((χ * normPower K a).infiniteComponent v x : ℂˣ) : ℂ) =
      ((χ.infiniteComponent v x : ℂˣ) : ℂ) * (((normPower K a).infiniteComponent v x : ℂˣ) : ℂ) := by
    rw [← Units.val_mul]
    exact congrArg Units.val (DFunLike.congr_fun (infiniteComponent_mul χ (normPower K a) v) x)
  have hN : (((normPower K a).infiniteComponent v x : ℂˣ) : ℂ) =
      ((‖(z : ℂ)‖ : ℝ) : ℂ) ^ (2 * a) := by
    change ((normPower K a (ideleClassMap K (infiniteIdeleInclusion K v x)) : ℂˣ) : ℂ) = _
    rw [normPower_apply, IdeleAbsoluteValue.ideleClass_class,
      IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion, hnorm,
      show v.mult = 2 by
        simp [InfinitePlace.mult, InfinitePlace.not_isReal_iff_isComplex.mpr hv],
      Real.log_pow, Complex.cpow_def_of_ne_zero (by exact_mod_cast hz0),
      ← Complex.ofReal_log (norm_nonneg _)]
    congr 1
    push_cast
    ring
  rw [h1, h2, hmul, hN]

/-- **Existence of the completed L-function.** Every Hecke character has a completed L-function
(`HeckeCharacter.IsCompletedLFunction`); it is the function `Λ` of Hecke's functional equation
(`heckeGlobalFunctionalEquation_proof`) for the standard additive character of the adeles. -/
theorem exists_isCompletedLFunction (χ : HeckeCharacter K) :
    ∃ Λ : ℂ → ℂ, χ.IsCompletedLFunction Λ := by
  classical
  let ψ := standardGlobalAdditiveCharacter K
  have hψ₀ : ∃ x : Adeles K, ψ x ≠ 1 := by
    by_contra! h
    exact ψ.nontrivial (DFunLike.ext _ _ h)
  have hψ := standardGlobalAdditiveCharacter_diagonal K
  have hH := heckeGlobalFunctionalEquation_proof.{u}
  obtain ⟨⟨hfin, hreal, hcpx⟩, hglob⟩ := hH K χ ψ hψ₀ hψ
  obtain ⟨⟨-, hreal', hcpx'⟩, -⟩ := hH K χ⁻¹ ψ hψ₀ hψ
  choose ψf hψf hμ using hfin
  choose aR haR using fun v : {v : InfinitePlace K // v.IsReal} => (hreal v.1 v.2).1
  choose dR hdR using fun v : {v : InfinitePlace K // v.IsReal} => (hreal v.1 v.2).2
  choose dR' hdR' using fun v : {v : InfinitePlace K // v.IsReal} => (hreal' v.1 v.2).2
  choose aC haC using fun v : {v : InfinitePlace K // v.IsComplex} => (hcpx v.1 v.2).1
  choose dC hdC using fun v : {v : InfinitePlace K // v.IsComplex} => (hcpx v.1 v.2).2
  choose dC' hdC' using fun v : {v : InfinitePlace K // v.IsComplex} => (hcpx' v.1 v.2).2
  have hG := hglob ψf hψf (fun v => Classical.choice (hμ v))
    aR haR aC haC dR dR' hdR hdR' dC dC' hdC hdC'
  dsimp only at hG
  obtain ⟨σ, Λ, Λd, S, hΛ, hΛd, hE, hS, hFE⟩ := hG
  exact ⟨Λ, hΛ, σ, dR, dC, hdR, hdC, fun s hs => (hE s hs).1⟩

/-- **Completed L-functions of a twist by a norm power.** Let `Λ` and `Λ'` be completed
L-functions of `χ` and of `χ ‖·‖^a`. Then `Λ' s = Λ (s + a)` at every `s` such that `Λ'` is
holomorphic at `s` and `Λ` at `s + a`. -/
theorem IsCompletedLFunction.eq_add_of_mul_normPower {χ : HeckeCharacter K} {Λ Λ' : ℂ → ℂ}
    {a : ℂ} (hΛ : χ.IsCompletedLFunction Λ)
    (hΛ' : (χ * normPower K a).IsCompletedLFunction Λ') {s : ℂ} (h' : AnalyticAt ℂ Λ' s)
    (h : AnalyticAt ℂ Λ (s + a)) : Λ' s = Λ (s + a) := by
  classical
  obtain ⟨hmer, σ₀, dR, dC, hdR, hdC, hprod⟩ := hΛ
  obtain ⟨hmer', σ₀', dR', dC', hdR', hdC', hprod'⟩ := hΛ'
  have hR : ∀ v (t : ℂ), (dR' v).lFactor.denominator t = (dR v).lFactor.denominator (t + a) :=
    fun v t => realCharacterData_lFactor_denominator_eq_of_twist
      (realCharacter_mul_normPower_of_isRealCharacterPresentation v.2 (hdR v) (hdR' v)) t
  have hC : ∀ v (t : ℂ), (dC' v).lFactor.denominator t = (dC v).lFactor.denominator (t + a) :=
    fun v t => complexCharacterData_lFactor_denominator_eq_of_twist
      (complexCharacter_mul_normPower_of_isComplexCharacterPresentation v.2 (hdC v) (hdC' v)) t
  -- the archimedean denominators of the twist do not vanish on a right half-plane
  let cR : {v : InfinitePlace K // v.IsReal} → ℂ := fun v =>
    (dR' v).exponent + ((dR' v).parity.val : ℂ)
  let cC : {v : InfinitePlace K // v.IsComplex} → ℂ := fun v =>
    (dC' v).exponent + ((dC' v).weight.natAbs : ℂ) / 2
  let B : ℝ := (∑ v, ‖cR v‖) + ∑ v, ‖cC v‖
  have hBR : ∀ v, ‖cR v‖ ≤ B := fun v =>
    le_add_of_le_of_nonneg (Finset.single_le_sum (fun w _ => norm_nonneg (cR w))
      (Finset.mem_univ v)) (Finset.sum_nonneg fun w _ => norm_nonneg (cC w))
  have hBC : ∀ v, ‖cC v‖ ≤ B := fun v =>
    le_add_of_nonneg_of_le (Finset.sum_nonneg fun w _ => norm_nonneg (cR w))
      (Finset.single_le_sum (fun w _ => norm_nonneg (cC w)) (Finset.mem_univ v))
  have hD : ∀ t : ℂ, B < t.re →
      (∏ v, (dR' v).lFactor.denominator t) * ∏ v, (dC' v).lFactor.denominator t ≠ 0 := by
    intro t ht
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
    · have hre : 0 < (t + cR v).re := by
        have := Complex.abs_re_le_norm (cR v)
        rw [Complex.add_re]
        linarith [abs_le.mp this, hBR v]
      simp only [LocalFactor.Archimedean.RealCharacterData.lFactor,
        LocalFactor.Archimedean.realTateL, LocalFactor.ReciprocalEntire.shift,
        LocalFactor.Archimedean.gammaReal]
      exact inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hre)
    · have hre : 0 < (t + cC v).re := by
        have := Complex.abs_re_le_norm (cC v)
        rw [Complex.add_re]
        linarith [abs_le.mp this, hBC v]
      simp only [LocalFactor.Archimedean.ComplexCharacterData.lFactor,
        LocalFactor.Archimedean.complexTateL, LocalFactor.ReciprocalEntire.shift,
        LocalFactor.Archimedean.gammaComplex]
      refine inv_ne_zero ?_
      rw [Complex.Gammaℂ_def]
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hre)
      intro h0
      rw [Complex.cpow_eq_zero_iff] at h0
      exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) h0.1
  -- agreement on a right half-plane
  let σ : ℝ := max (max σ₀' (σ₀ - a.re)) B
  have hagree : ∀ t : ℂ, σ < t.re → Λ' t = Λ (t + a) := by
    intro t ht
    have ht₀' : σ₀' < t.re := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    have ht₀ : σ₀ < (t + a).re := by
      have := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) ht
      rw [Complex.add_re]
      linarith
    have htB : B < t.re := lt_of_le_of_lt (le_max_right _ _) ht
    have h1 := hprod' t ht₀'
    have h2 := hprod (t + a) ht₀
    have hfun : (fun v : FinitePlace K =>
        LocalFactor.PadicAbelian.lFactor (CompletionPadic.topologicalData v)
          ((χ * normPower K a).finiteComponent v) t) =
        fun v => LocalFactor.PadicAbelian.lFactor (CompletionPadic.topologicalData v)
          (χ.finiteComponent v) (t + a) := by
      funext v
      exact KazhdanPatterson.finiteTateFactor_mul_normPower χ v t a
    rw [hfun] at h1
    have heq := h1.unique h2
    have hden : (∏ v, (dR v).lFactor.denominator (t + a)) *
        ∏ v, (dC v).lFactor.denominator (t + a) =
        (∏ v, (dR' v).lFactor.denominator t) * ∏ v, (dC' v).lFactor.denominator t := by
      simp only [hR, hC]
    rw [hden] at heq
    exact mul_right_cancel₀ (hD t htB) heq
  -- identity theorem
  let g : ℂ → ℂ := fun t => Λ' t - Λ (t + a)
  have hshift : ∀ t : ℂ, AnalyticAt ℂ (fun u : ℂ => u + a) t := fun t =>
    analyticAt_id.add analyticAt_const
  have hg : MeromorphicOn g Set.univ := fun t _ =>
    (hmer' t trivial).sub ((hmer (t + a) trivial).comp_analyticAt (g := fun u : ℂ => u + a) (x := t) (hshift t))
  let s₁ : ℂ := ((σ + 1 : ℝ) : ℂ)
  have hs₁ : meromorphicOrderAt g s₁ = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hopen : IsOpen {t : ℂ | σ < t.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : s₁ ∈ {t : ℂ | σ < t.re} := by
      simp only [Set.mem_ofPred_eq, s₁, Complex.ofReal_re]
      linarith
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with t ht
    simp only [g, hagree t ht, sub_self]
  have hs : meromorphicOrderAt g s = ⊤ :=
    hg.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ (Set.mem_univ s₁)
      (Set.mem_univ s) hs₁
  have hev : ∀ᶠ t in 𝓝[≠] s, g t = 0 := meromorphicOrderAt_eq_top_iff.mp hs
  have hcont : ContinuousAt g s := (h'.sub (h.comp_of_eq (hshift s) rfl)).continuousAt
  have h0 : g s = 0 := by
    have t1 : Tendsto g (𝓝[≠] s) (𝓝 (g s)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto g (𝓝[≠] s) (𝓝 0) := tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm)
    exact tendsto_nhds_unique t1 t2
  exact sub_eq_zero.mp h0

/-- On ideles, the Hecke character `‖·‖^a` is the complex power `x ↦ ‖x‖^a` of the idelic norm. -/
theorem normPower_onIdeles (a : ℂ) (x : Ideles K) :
    ((normPower K a).onIdeles x : ℂ) =
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ a := by
  have hpos : 0 < ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) := by
    have h := (IdeleAbsoluteValue.full K x).ne_zero
    positivity
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le]
  change (normPower K a (ideleClassMap K x) : ℂ) = _
  rw [normPower_apply, IdeleAbsoluteValue.ideleClass_class]
  ring_nf

/-- A Hecke character is determined by its values on ideles. -/
theorem ext_onIdeles {χ χ' : HeckeCharacter K}
    (h : ∀ x : Ideles K, (χ.onIdeles x : ℂ) = χ'.onIdeles x) : χ = χ' := by
  apply ContinuousMonoidHom.ext
  intro c
  refine Quotient.inductionOn c (fun x => ?_)
  exact Units.ext (h x)

/-- **Completed L-functions of characters with equal twists.** If
`χ'(x) ‖x‖^{z'} = χ(x) ‖x‖^z` for every idele `x`, then the completed L-functions satisfy
`Λ'(s') = Λ(s)` for `s = s' + z - z'`, wherever `Λ'` is holomorphic at `s'` and `Λ` at `s`. -/
theorem IsCompletedLFunction.eq_of_onIdeles_mul_cpow {χ χ' : HeckeCharacter K} {Λ Λ' : ℂ → ℂ}
    (hΛ : χ.IsCompletedLFunction Λ) (hΛ' : χ'.IsCompletedLFunction Λ') {z z' s s' : ℂ}
    (h : ∀ x : Ideles K, (χ'.onIdeles x : ℂ) *
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ z' =
      (χ.onIdeles x : ℂ) * (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ z)
    (hs : s = s' + (z - z')) (h' : AnalyticAt ℂ Λ' s') (h0 : AnalyticAt ℂ Λ s) :
    Λ' s' = Λ s := by
  have hχ : χ' = χ * normPower K (z - z') := by
    apply ext_onIdeles
    intro x
    have hpos : 0 < ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) := by
      have h := (IdeleAbsoluteValue.full K x).ne_zero
      positivity
    have hN : (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpos.ne'
    have hz' : (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ z' ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hN]
      exact Complex.exp_ne_zero _
    have hm : ((χ * normPower K (z - z')).onIdeles x : ℂ) =
        (χ.onIdeles x : ℂ) * ((normPower K (z - z')).onIdeles x : ℂ) := rfl
    rw [hm, normPower_onIdeles, Complex.cpow_sub _ _ hN]
    field_simp
    linear_combination h x
  subst hs
  rw [hχ] at hΛ'
  exact hΛ.eq_add_of_mul_normPower hΛ' h' h0

/-- **Completed L-functions of characters with reciprocal twists.** If
`χ'(x) ‖x‖^{z'} · χ(x) ‖x‖^z = 1` for every idele `x`, then a completed L-function `Λ'` of
`χ'⁻¹` and a completed L-function `Λ` of `χ` satisfy `Λ'(s') = Λ(s)` for `s = s' + z + z'`,
wherever `Λ'` is holomorphic at `s'` and `Λ` at `s`. -/
theorem IsCompletedLFunction.inv_eq_of_onIdeles_mul_cpow_eq_one {χ χ' : HeckeCharacter K}
    {Λ Λ' : ℂ → ℂ} (hΛ : χ.IsCompletedLFunction Λ) (hΛ' : χ'⁻¹.IsCompletedLFunction Λ')
    {z z' s s' : ℂ}
    (h : ∀ x : Ideles K, ((χ'.onIdeles x : ℂ) *
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ z') *
      ((χ.onIdeles x : ℂ) * (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ z) = 1)
    (hs : s = s' + (z + z')) (h' : AnalyticAt ℂ Λ' s') (h0 : AnalyticAt ℂ Λ s) :
    Λ' s' = Λ s := by
  refine hΛ.eq_of_onIdeles_mul_cpow hΛ' (z := z) (z' := -z') ?_ (by rw [hs]; ring) h' h0
  intro x
  have hpos : 0 < ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) := by
    have h := (IdeleAbsoluteValue.full K x).ne_zero
    positivity
  have hN : (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  have hz' : (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ z' ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hN]
    exact Complex.exp_ne_zero _
  have hχ' : (χ'.onIdeles x : ℂ) ≠ 0 := (χ'.onIdeles x).ne_zero
  have hinv : ((χ'⁻¹).onIdeles x : ℂ) = (χ'.onIdeles x : ℂ)⁻¹ := by
    change (((χ'.onIdeles x)⁻¹ : ℂˣ) : ℂ) = _
    exact Units.val_inv_eq_inv_val _
  rw [hinv, Complex.cpow_neg]
  field_simp
  linear_combination -(h x)

/-- **Completed L-functions of inverse characters with equal twists.** If
`χ'(x) ‖x‖^{z'} = χ(x) ‖x‖^z` for every idele `x`, then a completed L-function `Λ` of `χ⁻¹` and
a completed L-function `Λ'` of `χ'⁻¹` satisfy `Λ'(s') = Λ(s)` for `s = s' + (z' - z)`, wherever
`Λ'` is holomorphic at `s'` and `Λ` at `s`. -/
theorem IsCompletedLFunction.inv_eq_of_onIdeles_mul_cpow {χ χ' : HeckeCharacter K}
    {Λ Λ' : ℂ → ℂ} (hΛ : χ⁻¹.IsCompletedLFunction Λ) (hΛ' : χ'⁻¹.IsCompletedLFunction Λ')
    {z z' s s' : ℂ}
    (h : ∀ x : Ideles K, (χ'.onIdeles x : ℂ) *
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ z' =
      (χ.onIdeles x : ℂ) * (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ z)
    (hs : s = s' + (z' - z)) (h' : AnalyticAt ℂ Λ' s') (h0 : AnalyticAt ℂ Λ s) :
    Λ' s' = Λ s := by
  refine hΛ.eq_of_onIdeles_mul_cpow hΛ' (z := -z) (z' := -z') ?_ (by rw [hs]; ring) h' h0
  intro x
  have hinv : ∀ ψ : HeckeCharacter K, ((ψ⁻¹).onIdeles x : ℂ) = (ψ.onIdeles x : ℂ)⁻¹ := by
    intro ψ
    change (((ψ.onIdeles x)⁻¹ : ℂˣ) : ℂ) = _
    exact Units.val_inv_eq_inv_val _
  rw [hinv, hinv, Complex.cpow_neg, Complex.cpow_neg, ← mul_inv, ← mul_inv, h x]

end HeckeCharacter

end Langlands.Global
