import Langlands.Global.Hecke.HeckeLocalPoles
import Langlands.Global.Factors.HeckeFunctionalEquationProof
import Langlands.Global.Factors.HeckeCompletedLFunctionPolesStatement
import Langlands.Automorphic.CuspidalWhittaker.AdelicCharacter

/-!
# The poles of completed Hecke L-functions

This module proves `HeckeCompletedLFunctionPolesStatement`: a completed Hecke L-function `Λ` of
`χ` has a simple pole at `s₀` when `χ ‖·‖^{s₀}` is trivial or the idele norm, and is holomorphic
at `s₀` otherwise.

Write `e` for the total archimedean exponent of `χ` and `n = [K : ℚ]`. If `e + n (s₀ - 1) ≠ 0`,
the germ of `(s - s₀) Λ(s)` at `s₀` is described by `HeckePoles.exists_sub_mul_eventuallyEq`.
If `e + n (s₀ - 1) = 0`, the global functional equation `Λ(s) = ε(s) Λ^∨(1 - s)` moves the
question to the completed L-function `Λ^∨` of `χ⁻¹` at `1 - s₀`, where the exponent condition
holds; there `χ⁻¹ ‖·‖^{1 - s₀}` is trivial exactly when `χ ‖·‖^{s₀}` is the idele norm.
-/

noncomputable section

open Filter Topology NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module
open scoped NNReal Classical

namespace Langlands.Global

open LocalFactor.PadicAbelian CompletionPadic HeckeFunctionalEquation LocalFactor.Archimedean

universe u

namespace HeckePoles

variable {K : Type u} [Field K] [NumberField K]

/-- If `(s - s₀) Λ(s)` agrees off `s₀` near `s₀` with a function `h` holomorphic at `s₀`, and
`h(s₀) ≠ 0` exactly when `P ∨ Q`, then `Λ` has a simple pole at `s₀` under `P ∨ Q` and is
holomorphic at `s₀` otherwise, in the form of `HeckeCompletedLFunctionPolesStatement`. -/
theorem poles_of_germ {Λ h : ℂ → ℂ} {s₀ : ℂ} {P Q : Prop} (hh : AnalyticAt ℂ h s₀)
    (heq : (fun s => (s - s₀) * Λ s) =ᶠ[𝓝[≠] s₀] h) (hiff : h s₀ ≠ 0 ↔ P ∨ Q) :
    ((P ∨ Q) → ∃ c : ℂ → ℂ, AnalyticAt ℂ c s₀ ∧ c s₀ ≠ 0 ∧
        ∀ᶠ s in 𝓝 s₀, AnalyticAt ℂ Λ s → (s - s₀) * Λ s = c s) ∧
      (¬ P → ¬ Q → ∃ c : ℂ → ℂ, AnalyticAt ℂ c s₀ ∧
        ∀ᶠ s in 𝓝 s₀, AnalyticAt ℂ Λ s → Λ s = c s) :=
  ⟨fun hPQ => ⟨h, hh, hiff.mpr hPQ, eventually_sub_mul_eq_of_ne_zero hh heq (hiff.mpr hPQ)⟩,
    fun hP hQ => exists_eventually_eq_of_eq_zero hh heq
      (not_not.mp fun h0 => (hiff.mp h0).elim hP hQ)⟩

/-- `χ ‖·‖^s` is the idele norm exactly when `χ ‖·‖^{s - 1}` is trivial. -/
theorem twist_eq_norm_iff (χ : HeckeCharacter K) (s : ℂ) :
    (∀ x : Ideles K, (χ.onIdeles x : ℂ) *
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ s =
          (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)) ↔
      ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ (s - 1) = 1 := by
  refine forall_congr' fun x => ?_
  have hN : (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (IdeleAbsoluteValue.full_pos K x).ne'
  rw [Complex.cpow_sub _ _ hN, Complex.cpow_one, mul_div_assoc', div_eq_one_iff_eq hN]

/-- `χ⁻¹ ‖·‖^{1 - s}` is trivial exactly when `χ ‖·‖^{s - 1}` is trivial. -/
theorem inv_twist_eq_one_iff (χ : HeckeCharacter K) (s : ℂ) :
    (∀ x : Ideles K, ((χ⁻¹).onIdeles x : ℂ) *
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ (1 - s) = 1) ↔
      ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ (s - 1) = 1 := by
  refine forall_congr' fun x => ?_
  have hχ : ((χ⁻¹).onIdeles x : ℂ) = (χ.onIdeles x : ℂ)⁻¹ := by
    rw [← Units.val_inv_eq_inv_val]
    rfl
  rw [hχ, show (1 : ℂ) - s = -(s - 1) by ring, Complex.cpow_neg, ← mul_inv, inv_eq_one]

/-- The total exponent of presentations of `χ⁻¹` is minus that of presentations of `χ`. -/
theorem scalingExponent_inv (χ : HeckeCharacter K)
    (dR dR' : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (hR : ∀ v, IsRealCharacterPresentation v.2 (χ.infiniteComponent v.1) (dR v))
    (hR' : ∀ v, IsRealCharacterPresentation v.2 (χ⁻¹.infiniteComponent v.1) (dR' v))
    (dC dC' : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData)
    (hC : ∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v))
    (hC' : ∀ v, IsComplexCharacterPresentation v.2 (χ⁻¹.infiniteComponent v.1) (dC' v)) :
    scalingExponent dR' dC' = -scalingExponent dR dC := by
  have hRel : ∀ v, (dR' v).exponent = -(dR v).exponent := fun v =>
    (RealCharacterData.parity_eq_and_exponent_eq_neg_of_inv _ _
      (realCharacter_inv_of_presentation χ v.2 (hR v) (hR' v))).2
  have hCel : ∀ v, (dC' v).exponent = -(dC v).exponent := fun v =>
    (ComplexCharacterData.weight_eq_neg_and_exponent_eq_neg_of_inv _ _
      (complexCharacter_inv_of_presentation χ v.2 (hC v) (hC' v))).2
  simp only [scalingExponent, hRel, hCel, Finset.sum_neg_distrib]
  ring

end HeckePoles

open HeckePoles

/-- **The poles of completed Hecke L-functions** (Hecke; Tate's thesis, Main Theorem 4.4.1). -/
theorem heckeCompletedLFunctionPoles_proof : HeckeCompletedLFunctionPolesStatement.{u} := by
  intro K _ _ χ Λ hΛ s₀
  obtain ⟨hmer, σ₀, dR, dC, hR, hC, hprod⟩ := hΛ
  have hn : ((finrank ℝ (mixedSpace K) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  by_cases hB : scalingExponent dR dC + finrank ℝ (mixedSpace K) * (s₀ - 1) = 0
  · -- `χ ‖·‖^{s₀}` is not trivial
    have hP : ¬ ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ s₀ = 1 := fun hT => by
      have h := scalingExponent_add_eq_zero_of_trivial (χ := χ) (dR := dR) (dC := dC)
        (hR := hR) (hC := hC) hT
      apply hn
      linear_combination h - hB
    -- the functional equation with the standard additive character
    set ψ := standardGlobalAdditiveCharacter K
    have hdiag : ∀ x : K, ψ (diagonal K x) = 1 := standardGlobalAdditiveCharacter_diagonal K
    have hψ : ∃ x : Adeles K, ψ x ≠ 1 :=
      Automorphic.CuspidalWhittaker.exists_adelicCharacter_ne_one K
    obtain ⟨⟨hloc, hreal, hcpx⟩, hFE⟩ := heckeGlobalFunctionalEquation_proof K χ ψ hψ hdiag
    obtain ⟨-, hreal', hcpx'⟩ := localData χ⁻¹ ψ hdiag
    choose ψf hf hμ using hloc
    let μ : ∀ v, SelfDualHaar (topologicalData v) (ψf v) := fun v => (hμ v).some
    choose aR hRa using fun v : {v : InfinitePlace K // v.IsReal} => (hreal v.1 v.2).1
    choose aC hCa using fun v : {v : InfinitePlace K // v.IsComplex} => (hcpx v.1 v.2).1
    choose dR' hR' using fun v : {v : InfinitePlace K // v.IsReal} => (hreal' v.1 v.2).2
    choose dC' hC' using fun v : {v : InfinitePlace K // v.IsComplex} => (hcpx' v.1 v.2).2
    obtain ⟨σ, Λ₁, Λd, S, hmer₁, hmerd, hprods, -, hcod⟩ :=
      hFE ψf hf μ aR hRa aC hCa dR dR' hR hR' dC dC' hC hC'
    obtain ⟨E, -, σA, -, -, hE0, -, hZ, -, -⟩ :=
      exists_archimedeanZeta χ aR aC dR dR' hR hR' dC dC' hC hC'
    -- `Λ = Λ₁` near `s₀`
    have hagree : ∀ s : ℂ, max σ₀ (max σ σA) < s.re → Λ s = Λ₁ s := by
      intro s hs
      have hs₀ : σ₀ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
      have hsσ : σ < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs
      have hsA : σA < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs
      have hne := hZ s hsA
      have hD : (∏ v, (dR v).lFactor.denominator s) * ∏ v, (dC v).lFactor.denominator s ≠ 0 :=
        right_ne_zero_of_mul (hne ▸ hE0 s)
      exact mul_right_cancel₀ hD ((hprod s hs₀).unique (hprods s hsσ).1)
    have hΛ₁ : Λ =ᶠ[𝓝[≠] s₀] Λ₁ := eventuallyEq_nhdsNE_of_eq_of_lt_re hmer hmer₁ hagree s₀
    -- the epsilon factor
    set εf : ℂ → ℂ := fun s => ∏ v ∈ S, finiteEpsilon χ ψf μ v s with hεf
    set εi : ℂ → ℂ := fun s =>
      (∏ v, ((dR v).epsilon (aR v) (NNReal.sqrt ‖((aR v : ℝ))‖₊)
          (NNReal.sqrt_pos.mpr (nnnorm_pos.mpr (aR v).ne_zero)) s : ℂ)) *
        ∏ v, ((dC v).epsilon (aC v) ‖((aC v : ℂ))‖₊
          (nnnorm_pos.mpr (aC v).ne_zero) s : ℂ) with hεi
    have hcod' : ∀ᶠ s in 𝓝[≠] s₀, Λ₁ s = εf s * εi s * Λd (1 - s) :=
      hcod.filter_mono (nhdsNE_le_codiscrete s₀)
    have hdf : ∀ v, Differentiable ℂ (finiteEpsilon χ ψf μ v) := finiteEpsilon_differentiable χ ψf μ
    have hdR : ∀ v, Differentiable ℂ (fun s => ((dR v).epsilon (aR v) (NNReal.sqrt ‖((aR v : ℝ))‖₊)
        (NNReal.sqrt_pos.mpr (nnnorm_pos.mpr (aR v).ne_zero)) s : ℂ)) := fun v =>
      (dR v).differentiable_epsilon _ _ _
    have hdC : ∀ v, Differentiable ℂ (fun s => ((dC v).epsilon (aC v) ‖((aC v : ℂ))‖₊
        (nnnorm_pos.mpr (aC v).ne_zero) s : ℂ)) := fun v =>
      (dC v).differentiable_epsilon _ _ _
    have hε : Differentiable ℂ (fun s => εf s * εi s) :=
      (Differentiable.fun_finsetProd fun v _ => hdf v).mul
        ((Differentiable.fun_finsetProd fun v _ => hdR v).mul
          (Differentiable.fun_finsetProd fun v _ => hdC v))
    have hε0 : εf s₀ * εi s₀ ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => finiteEpsilon_ne_zero χ ψf μ v s₀)
        (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => Units.ne_zero _)
          (Finset.prod_ne_zero_iff.mpr fun v _ => Units.ne_zero _))
    -- the germ of the dual function at `1 - s₀`
    have hB' : scalingExponent dR' dC' + finrank ℝ (mixedSpace K) * ((1 - s₀) - 1) ≠ 0 := by
      rw [scalingExponent_inv χ dR dR' hR hR' dC dC' hC hC']
      intro h0
      apply hn
      linear_combination -h0 - hB
    obtain ⟨h', hh', heq', hiff'⟩ :=
      exists_sub_mul_eventuallyEq χ⁻¹ hmerd dR' hR' dC' hC' (fun s hs => (hprods s hs).2) hB'
    have ht : Tendsto (fun s : ℂ => 1 - s) (𝓝[≠] s₀) (𝓝[≠] (1 - s₀)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((continuous_const.sub continuous_id).tendsto s₀).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs h => hs (sub_right_inj.mp h)⟩
    have heq'' := heq'.comp_tendsto ht
    have hsub : AnalyticAt ℂ (fun s : ℂ => 1 - s) s₀ := analyticAt_const.sub analyticAt_id
    refine poles_of_germ (h := fun s => -(εf s * εi s) * h' (1 - s))
      ((hε.analyticAt s₀).neg.mul (hh'.comp_of_eq hsub rfl)) ?_ ?_
    · filter_upwards [hΛ₁, hcod', heq''] with s h1 h2 h3
      simp only [Function.comp_apply] at h3
      rw [h1, h2, ← h3]
      ring
    · show -(εf s₀ * εi s₀) * h' (1 - s₀) ≠ 0 ↔ _
      rw [mul_ne_zero_iff, and_iff_right (neg_ne_zero.mpr hε0), hiff', inv_twist_eq_one_iff,
        ← twist_eq_norm_iff]
      exact (or_iff_right hP).symm
  · obtain ⟨h, hh, heq, hiff⟩ := exists_sub_mul_eventuallyEq χ hmer dR hR dC hC hprod hB
    have hQ : ¬ ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ s₀ =
          (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) := fun hN =>
      hB (scalingExponent_add_eq_zero_of_trivial (χ := χ) (dR := dR) (dC := dC) (hR := hR)
        (hC := hC) ((twist_eq_norm_iff χ s₀).mp hN))
    exact poles_of_germ hh heq (hiff.trans (or_iff_left hQ).symm)

end Langlands.Global
