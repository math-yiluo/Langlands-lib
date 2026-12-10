import Langlands.Covering.KazhdanPatterson.KPCompletedSphericalBridge
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.GDelta.Basic

/-! # A uniform domain for partial spherical quotients -/

noncomputable section

open Filter Set
open scoped NNReal Topology

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.HeckeEulerProduct
open IsDedekindDomain

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- Every finite reciprocal Euler factor has its zeros on the same vertical line. -/
theorem re_eq_neg_of_finiteHeckeDenominator_eq_zero {χ : HeckeCharacter K} {β : ℝ}
    (hχ : ∀ x : Ideles K,
      ‖(χ.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ β)
    {v : FinitePlace K} {s : ℂ} (h : 1 - coeff χ v s = 0) : s.re = -β := by
  have he : coeff χ v s = 1 := (sub_eq_zero.mp h).symm
  have hN : 1 < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hNpos : 0 < (Ideal.absNorm v.asIdeal : ℝ) := zero_lt_one.trans hN
  unfold coeff at he
  split_ifs at he
  · have hnorm := congrArg norm he
    rw [norm_mul, norm_one, norm_finiteComponent_uniformizer_of_norm_onIdeles hχ,
      norm_spectralVariable, ← Real.rpow_add hNpos] at hnorm
    have hs := (Real.rpow_right_inj hNpos hN.ne').mp
      (hnorm.trans (Real.rpow_zero (Ideal.absNorm v.asIdeal : ℝ)).symm)
    linarith
  · exact (zero_ne_one he).elim

private theorem isClosed_isNowhereDense_nonanalytic {f : ℂ → ℂ} (hf : Meromorphic f) :
    IsClosed ({s | AnalyticAt ℂ f s}ᶜ : Set ℂ) ∧ IsNowhereDense {s | AnalyticAt ℂ f s}ᶜ := by
  let U := {s | AnalyticAt ℂ f s}
  have hU : U ∈ Filter.codiscrete ℂ :=
    hf.meromorphicOn.analyticAt_mem_codiscreteWithin (U := univ)
  have hDense : Dense U := by
    intro s
    rw [mem_closure_iff_nhds]
    intro V hV
    exact Filter.nonempty_of_mem
      (inter_mem (nhdsWithin_le_nhds hV) (mem_codiscrete_iff_forall_mem_nhdsNE.mp hU s))
  exact isClosed_compl_and_isNowhereDense_compl.mpr ⟨(mem_codiscrete'.mp hU).1, hDense⟩

/-- For a fixed Hecke character, the spherical quotients for all finite sets of omitted places
have meromorphic representatives on one common domain of holomorphy. -/
def KPPartialSphericalUniformContinuationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (χ : HeckeCharacter K) (Λ : ℂ → ℂ) (β : ℝ),
    χ.IsCompletedLFunction Λ →
    (∀ x : Ideles K, ‖(χ.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ β) →
    ∃ (Z : Set ℂ) (B : ℝ) (F : Finset (FinitePlace K) → ℂ → ℂ),
      IsClosed Z ∧ IsNowhereDense Z ∧
      (∀ S, Meromorphic (F S) ∧ AnalyticOnNhd ℂ (F S) Zᶜ) ∧
      ∀ S s, B < s.re → F S s = kpPartialSphericalFactor χ S s

theorem kpPartialSphericalUniformContinuation : KPPartialSphericalUniformContinuationStatement.{u} :=
  by
    classical
    intro K _ _ χ Λ β hΛ hχ
    obtain ⟨dR, dC, B, _, _, _, hEq⟩ := exists_kpPartialSphericalFactor_completion hΛ hχ
    let D := kpSphericalComplementDenominator χ dR dC
    let P (S : Finset (FinitePlace K)) (s : ℂ) := ∏ v ∈ S, (1 - coeff χ v s)
    have hD (S : Finset (FinitePlace K)) (s : ℂ) : D S s = D ∅ s * P S s := by
      simp [D, P, kpSphericalComplementDenominator]
    have hDEntire (S : Finset (FinitePlace K)) : Differentiable ℂ (D S) :=
      differentiable_kpSphericalComplementDenominator χ dR dC S
    have hPEntire (S : Finset (FinitePlace K)) : Differentiable ℂ (fun s => P S (s + 1)) := by
      have hP : Differentiable ℂ (P S) := Differentiable.fun_finsetProd fun v _ =>
        (differentiable_const 1).sub (differentiable_coeff χ v)
      exact hP.comp (differentiable_id.add_const 1)
    let G (s : ℂ) := Λ s / (Λ (s + 1) * D ∅ (s + 1))
    have hΛmer : Meromorphic Λ := meromorphicOn_univ.mp hΛ.1
    have hShift : Meromorphic (fun s : ℂ => Λ (s + 1)) :=
      fun s => (hΛmer (s + 1)).comp_analyticAt (g := fun z : ℂ => z + 1) (by fun_prop)
    have hG : Meromorphic G := hΛmer.div (hShift.mul (fun s =>
      (((hDEntire ∅).comp (differentiable_id.add_const 1)).analyticAt s).meromorphicAt))
    let F (S : Finset (FinitePlace K)) (s : ℂ) := G s * (D S s / P S (s + 1))
    let line : Set ℂ := Complex.re ⁻¹' ({-β - 1} : Set ℝ)
    have hline : IsClosed line := isClosed_singleton.preimage Complex.continuous_re
    have hlineNd : IsNowhereDense line := hline.isNowhereDense_iff.mpr (by
      change interior (Complex.re ⁻¹' ({-β - 1} : Set ℝ)) = ∅
      rw [← Complex.isOpenMap_re.preimage_interior_eq_interior_preimage Complex.continuous_re,
        interior_singleton, preimage_empty])
    obtain ⟨hClosed, hNd⟩ := isClosed_isNowhereDense_nonanalytic hG
    refine ⟨{s | AnalyticAt ℂ G s}ᶜ ∪ line, B, F, hClosed.union hline, hNd.union hlineNd, ?_, ?_⟩
    · intro S
      refine ⟨fun s => (hG s).mul (((hDEntire S).analyticAt s).meromorphicAt.div
        ((hPEntire S).analyticAt s).meromorphicAt), fun s hs => ?_⟩
      have hGs : AnalyticAt ℂ G s := by
        by_contra hn
        exact hs (mem_union_left line hn)
      have hPs : P S (s + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ hv => by
        have hr := re_eq_neg_of_finiteHeckeDenominator_eq_zero hχ hv
        simp only [Complex.add_re, Complex.one_re] at hr
        have hLineMem : s ∈ line := by
          change s.re = -β - 1
          linarith
        exact hs (mem_union_right _ hLineMem)
      exact hGs.mul (((hDEntire S).analyticAt s).div ((hPEntire S).analyticAt s) hPs)
    · intro S s hs
      have hs' : B < (s + 1).re := by
        simp only [Complex.add_re, Complex.one_re]
        linarith
      have hNonzero := (hEq S (s + 1) hs').1
      change Λ s / (Λ (s + 1) * D ∅ (s + 1)) * (D S s / P S (s + 1)) = _
      rw [div_mul_div_comm, mul_assoc, ← hD S (s + 1), mul_comm (Λ (s + 1)), ← div_div, mul_div_assoc (Λ s),
        ← (hEq S s hs).2, mul_div_cancel_left₀ _ hNonzero]

end Langlands.KazhdanPatterson
