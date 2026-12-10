import Langlands.Automorphic.AssociatedAdditiveInputs
import Langlands.Global.Factors.HeckeCompletedLFunction
import Langlands.Global.Factors.HeckeFunctionalEquationProof
import Langlands.Global.Factors.RelativeWeilAssemblyHecke

/-! # The functional equation for prescribed completed Hecke L-functions -/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.Global.HeckeCharacter

open NumberField Filter
open HeckeFunctionalEquation CompletionPadic
open FunctionalEquationComparison FunctionalEquationComparison.RelativeWeilEngine
open scoped Classical

variable {K : Type u} [Field K] [NumberField K]

/-- The functional equation with an entire nowhere vanishing epsilon factor and reflection
`s ↦ 1 - s`. -/
def HasCompletedFunctionalEquation (Λ Λdual : ℂ → ℂ) : Prop :=
  ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s, E s ≠ 0) ∧
    ∀ᶠ s in codiscrete ℂ, Λ s = E s * Λdual (1 - s)

private theorem meromorphicEq_of_common_hecke_eulerProduct
    (χ : HeckeCharacter K) {Λ L : ℂ → ℂ}
    (hΛ : MeromorphicOn Λ Set.univ) (hL : MeromorphicOn L Set.univ)
    {dR : {v : InfinitePlace K // v.IsReal} → LocalFactor.Archimedean.RealCharacterData}
    {dC : {v : InfinitePlace K // v.IsComplex} → LocalFactor.Archimedean.ComplexCharacterData}
    {σ : ℝ} (hprod : ∀ s : ℂ, σ < s.re →
      HasProd (fun v => heckeL χ v s) (Λ s * heckeInfiniteDenominator dR dC s) ∧
      HasProd (fun v => heckeL χ v s) (L s * heckeInfiniteDenominator dR dC s)) :
    MeromorphicEq Λ L := by
  let Δ := heckeInfiniteDenominator dR dC
  have hΔ := nonzeroMeromorphic_heckeInfiniteDenominator dR dC
  have hΛΔ : Meromorphic (Λ * Δ) := Meromorphic.mul (fun s => hΛ s trivial) hΔ.1
  have hLΔ : Meromorphic (L * Δ) := Meromorphic.mul (fun s => hL s trivial) hΔ.1
  have hEq : MeromorphicEq (Λ * Δ) (L * Δ) :=
    eq_on_halfplane_meromorphicEq hΛΔ hLΔ fun s hs =>
      (hprod s hs).1.unique (hprod s hs).2
  intro s
  filter_upwards [hEq s, hΔ.eventually_ne_zero s] with t he hne
  exact mul_right_cancel₀ hne he

/-- Completed L-functions of `χ` and `χ⁻¹` satisfy Tate's functional equation with an entire
nowhere vanishing epsilon factor. The identity holds away from a discrete set. -/
theorem IsCompletedLFunction.exists_functionalEquation
    {χ : HeckeCharacter K} {Λ Λdual : ℂ → ℂ}
    (hΛ : χ.IsCompletedLFunction Λ) (hdual : χ⁻¹.IsCompletedLFunction Λdual) :
    HasCompletedFunctionalEquation Λ Λdual := by
  obtain ⟨hmer, σ₀, dR, dC, hdR, hdC, hprod⟩ := hΛ
  obtain ⟨hmer', σ₀', dR', dC', hdR', hdC', hprod'⟩ := hdual
  let ψ := standardGlobalAdditiveCharacter K
  have hψ₀ : ∃ x : Adeles K, ψ x ≠ 1 := by
    by_contra! h
    exact ψ.nontrivial (DFunLike.ext _ _ h)
  have hψ := standardGlobalAdditiveCharacter_diagonal K
  obtain ⟨⟨hfin, hreal, hcpx⟩, hglob⟩ :=
    heckeGlobalFunctionalEquation_proof K χ ψ hψ₀ hψ
  choose ψf hψf hμ using hfin
  choose aR haR using fun v : {v : InfinitePlace K // v.IsReal} => (hreal v.1 v.2).1
  choose aC haC using fun v : {v : InfinitePlace K // v.IsComplex} => (hcpx v.1 v.2).1
  let μ := fun v => Classical.choice (hμ v)
  obtain ⟨σ, L, Ldual, S, hL, hLdual, hLprod, -, hFE⟩ :=
    hglob ψf hψf μ aR haR aC haC dR dR' hdR hdR' dC dC' hdC hdC'
  have heq : MeromorphicEq Λ L :=
    meromorphicEq_of_common_hecke_eulerProduct χ hmer hL (dR := dR) (dC := dC)
      (σ := max σ₀ σ) fun s hs =>
        ⟨hprod s ((le_max_left _ _).trans_lt hs), (hLprod s ((le_max_right _ _).trans_lt hs)).1⟩
  have heq' : MeromorphicEq Ldual Λdual :=
    meromorphicEq_of_common_hecke_eulerProduct χ⁻¹ hLdual hmer' (dR := dR') (dC := dC')
      (σ := max σ σ₀') fun s hs =>
        ⟨(hLprod s ((le_max_left _ _).trans_lt hs)).2, hprod' s ((le_max_right _ _).trans_lt hs)⟩
  let E : ℂ → ℂ := fun s =>
    (∏ v ∈ S, finiteEpsilon χ ψf μ v s) * heckeInfiniteEpsilon dR dC aR aC s
  refine ⟨E, ?_, ?_, ?_⟩
  · unfold E heckeInfiniteEpsilon
    refine (Differentiable.fun_finsetProd (fun v _ => finiteEpsilon_differentiable χ ψf μ v)).mul
      (Differentiable.mul ?_ ?_)
    · exact Differentiable.fun_finsetProd fun v _ => (dR v).differentiable_epsilon _ _ _
    · exact Differentiable.fun_finsetProd fun v _ => (dC v).differentiable_epsilon _ _ _
  · intro s
    unfold E heckeInfiniteEpsilon
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => finiteEpsilon_ne_zero χ ψf μ v s)
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => Units.ne_zero _)
        (Finset.prod_ne_zero_iff.mpr fun v _ => Units.ne_zero _))
  · change ∀ᶠ s in codiscrete ℂ, L s = E s * Ldual (1 - s) at hFE
    filter_upwards [hFE, eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr heq,
      eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr heq'.reflect] with s h hh hh'
    exact hh.trans (h.trans (congrArg (E s * ·) hh'))

end Langlands.Global.HeckeCharacter
