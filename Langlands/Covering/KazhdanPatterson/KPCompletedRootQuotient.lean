import Langlands.Covering.KazhdanPatterson.KPPartialSphericalUniformContinuation

/-! # Uniform domains for completed root quotients with selected places -/

noncomputable section

open Filter Set
open scoped NNReal Topology

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.HeckeEulerProduct Langlands.Global.HeckeFunctionalEquation
open LocalFactor.Archimedean
open IsDedekindDomain

universe u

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

/-- In the right half-plane, the partial spherical factor is the product of the
reciprocal local factors at the selected places and a completed quotient. The
completed quotients have a common holomorphy domain as the selected set varies. -/
def KPCompletedRootQuotientStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (χ : HeckeCharacter K) (Λ : ℂ → ℂ) (β : ℝ),
    χ.IsCompletedLFunction Λ →
    (∀ x : Ideles K, ‖(χ.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ β) →
    ∃ (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
      (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData)
      (Z : Set ℂ) (B : ℝ) (Q : Finset (FinitePlace K) → ℂ → ℂ),
      (∀ v, IsRealCharacterPresentation v.2 (χ.infiniteComponent v.1) (dR v)) ∧
      (∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v)) ∧
      IsClosed Z ∧ IsNowhereDense Z ∧
      (∀ S, Meromorphic (Q S) ∧ AnalyticOnNhd ℂ (Q S) Zᶜ) ∧
      ∀ S s, B < s.re →
        kpPartialSphericalFactor χ S s = kpSphericalComplementDenominator χ dR dC S s * Q S s

theorem kpCompletedRootQuotient : KPCompletedRootQuotientStatement.{u} := by
  classical
  intro K _ _ χ Λ β hΛ hχ
  obtain ⟨dR, dC, B, hR, hC, _, hEq⟩ := exists_kpPartialSphericalFactor_completion hΛ hχ
  let D := kpSphericalComplementDenominator χ dR dC
  let P (S : Finset (FinitePlace K)) (s : ℂ) := ∏ v ∈ S, (1 - coeff χ v s)
  have hD (S : Finset (FinitePlace K)) (s : ℂ) : D S s = D ∅ s * P S s := by
    simp [D, P, kpSphericalComplementDenominator]
  have hPEntire (S : Finset (FinitePlace K)) : Differentiable ℂ (fun s => P S (s + 1)) := by
    have hP : Differentiable ℂ (P S) := Differentiable.fun_finsetProd fun v _ =>
      (differentiable_const 1).sub (differentiable_coeff χ v)
    exact hP.comp (differentiable_id.add_const 1)
  let G (s : ℂ) := Λ s / (Λ (s + 1) * D ∅ (s + 1))
  have hΛmer : Meromorphic Λ := meromorphicOn_univ.mp hΛ.1
  have hShift : Meromorphic (fun s : ℂ => Λ (s + 1)) :=
    fun s => (hΛmer (s + 1)).comp_analyticAt (g := fun z : ℂ => z + 1) (by fun_prop)
  have hDEntire : Differentiable ℂ (D ∅) :=
    differentiable_kpSphericalComplementDenominator χ dR dC ∅
  have hG : Meromorphic G := hΛmer.div (hShift.mul (fun s =>
    ((hDEntire.comp (differentiable_id.add_const 1)).analyticAt s).meromorphicAt))
  let Q (S : Finset (FinitePlace K)) (s : ℂ) := G s / P S (s + 1)
  let line : Set ℂ := Complex.re ⁻¹' ({-β - 1} : Set ℝ)
  have hline : IsClosed line := isClosed_singleton.preimage Complex.continuous_re
  have hlineNd : IsNowhereDense line := hline.isNowhereDense_iff.mpr (by
    change interior (Complex.re ⁻¹' ({-β - 1} : Set ℝ)) = ∅
    rw [← Complex.isOpenMap_re.preimage_interior_eq_interior_preimage Complex.continuous_re,
      interior_singleton, preimage_empty])
  obtain ⟨hClosed, hNd⟩ := isClosed_isNowhereDense_nonanalytic hG
  refine ⟨dR, dC, {s | AnalyticAt ℂ G s}ᶜ ∪ line, B, Q, hR, hC, hClosed.union hline,
    hNd.union hlineNd, ?_, ?_⟩
  · intro S
    refine ⟨hG.div (fun s => ((hPEntire S).analyticAt s).meromorphicAt), fun s hs => ?_⟩
    have hGs : AnalyticAt ℂ G s := by
      by_contra hn
      exact hs (mem_union_left line hn)
    have hPs : P S (s + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ hv => by
      have hr := re_eq_neg_of_finiteHeckeDenominator_eq_zero hχ hv
      simp only [Complex.add_re, Complex.one_re] at hr
      have hl : s ∈ line := by
        change s.re = -β - 1
        linarith
      exact hs (mem_union_right _ hl)
    exact hGs.div ((hPEntire S).analyticAt s) hPs
  · intro S s hs
    have hs' : B < (s + 1).re := by
      simp only [Complex.add_re, Complex.one_re]
      linarith
    have hQ : Q S s = (Λ s / D S (s + 1)) / Λ (s + 1) := by
      change (Λ s / (Λ (s + 1) * D ∅ (s + 1))) / P S (s + 1) = _
      rw [div_div, mul_assoc, ← hD S (s + 1), mul_comm (Λ (s + 1)), ← div_div]
    change _ = D S s * Q S s
    rw [hQ, ← mul_div_assoc, ← mul_div_assoc, mul_comm (D S s), mul_div_assoc,
      ← (hEq S s hs).2, mul_comm (Λ (s + 1)), mul_div_cancel_right₀ _ (hEq S (s + 1) hs').1]

end Langlands.KazhdanPatterson
