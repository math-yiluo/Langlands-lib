import Langlands.Global.Factors.HeckeCompletedLFunction
import Langlands.Global.Factors.HeckeFunctionalEquationProof
import Langlands.Global.Factors.HeckeEpsilonProduct
import Langlands.Global.Factors.RelativeWeilAssemblyHecke
import Langlands.Automorphic.AssociatedAdditiveInputs

/-!
# The completed L-function of the inverse of a Hecke character

For a Hecke character `χ` with completed L-function `Λ` (`HeckeCharacter.IsCompletedLFunction`),
Hecke's functional equation `Λ(s) = ε(s) Λ^∨(1 - s)` (Tate 1979, Theorem 3.5.3; in the Library
`heckeGlobalFunctionalEquation_proof`) relates `Λ` to a completed L-function `Λ^∨` of `χ⁻¹` by an
entire nowhere-vanishing factor `ε`. A completed L-function is determined only off a discrete set,
so the equation holds off a discrete set. The theorem
`HeckeCharacter.IsCompletedLFunction.exists_inv_one_sub` chooses the completed L-function `Λ'` of
`χ⁻¹` so that on a given right half-plane the equation `Λ'(1 - z) = e(z) Λ(z)` with
`e = ε⁻¹` holds exactly at every point `z` where `Λ` is holomorphic, and `Λ'` is holomorphic at
`1 - z` there.
-/

noncomputable section

universe u

namespace Langlands.Global

open NumberField HeckeFunctionalEquation Filter Set
open FunctionalEquationComparison FunctionalEquationComparison.RelativeWeilEngine
open scoped _root_.Topology

variable {K : Type u} [Field K] [NumberField K]

/-- Two functions meromorphic on `ℂ` whose products with a meromorphic function `d` with nonzero
germs agree on a right half-plane agree off a discrete set. -/
theorem eventuallyEq_codiscrete_of_mul_eq_on_right {f g d : ℂ → ℂ}
    (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ) (hd : NonzeroMeromorphic d)
    {a : ℝ} (he : ∀ s : ℂ, a < s.re → f s * d s = g s * d s) :
    f =ᶠ[codiscrete ℂ] g := by
  let z : ℂ := (a + 1 : ℝ)
  have hza : a < z.re := by change a < a + 1; linarith
  have hdz : ∀ᶠ w in 𝓝[≠] z, d w ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hd.1 z)).mp (hd.2 z)
  have hz : (f - g) =ᶠ[𝓝[≠] z] 0 := by
    filter_upwards [hdz, nhdsWithin_le_nhds
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hza)] with s hs hre
    have hfg : f s = g s := mul_right_cancel₀ hs (he s hre)
    simp only [Pi.sub_apply, Pi.zero_apply, hfg, sub_self]
  have hm := hf.sub hg
  have ho := meromorphicOrderAt_eq_top_iff.mpr hz
  refine eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr (fun s => ?_)
  have hs := hm.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ z) (mem_univ s) ho
  exact (eventuallyEq_iff_sub).mpr (meromorphicOrderAt_eq_top_iff.mp hs)

/-- A property holding off a discrete set holds at `1 - s` off a discrete set. -/
theorem eventually_codiscrete_one_sub {p : ℂ → Prop}
    (h : ∀ᶠ u in codiscrete ℂ, p u) : ∀ᶠ s in codiscrete ℂ, p (1 - s) := by
  rw [eventually_codiscrete_iff_forall_eventually_nhdsNE] at h ⊢
  intro x
  have ht : Tendsto (fun s : ℂ => 1 - s) (𝓝[≠] x) (𝓝[≠] (1 - x)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_const.sub continuous_id).tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
      exact fun h' => hs (sub_right_injective h')
  exact ht.eventually (h (1 - x))

/-- **Hecke's functional equation, pointwise.** Let `Λ` be a completed L-function of the Hecke
character `χ` and `τ` a real number. There are a completed L-function `Λ'` of `χ⁻¹` and an entire
function `e` such that at every `z` with `τ < Re z` at which `Λ` is holomorphic, `Λ'` is
holomorphic at `1 - z` and `Λ'(1 - z) = e(z) Λ(z)`. Here `e` is the reciprocal of the epsilon
factor of Hecke's functional equation. -/
theorem HeckeCharacter.IsCompletedLFunction.exists_inv_one_sub {χ : HeckeCharacter K}
    {Λ : ℂ → ℂ} (hΛ : χ.IsCompletedLFunction Λ) (τ : ℝ) :
    ∃ Λ' e : ℂ → ℂ, χ⁻¹.IsCompletedLFunction Λ' ∧ Differentiable ℂ e ∧
      ∀ z : ℂ, τ < z.re → AnalyticAt ℂ Λ z →
        AnalyticAt ℂ Λ' (1 - z) ∧ Λ' (1 - z) = e z * Λ z := by
  classical
  obtain ⟨hmer, σ₀, dR, dC, hdR, hdC, hprod⟩ := hΛ
  let ψ := standardGlobalAdditiveCharacter K
  have hψ₀ : ∃ x : Adeles K, ψ x ≠ 1 := by
    by_contra! h
    exact ψ.nontrivial (DFunLike.ext _ _ h)
  have hψ := standardGlobalAdditiveCharacter_diagonal K
  have hH := heckeGlobalFunctionalEquation_proof.{u}
  choose ψf hψf hμ using (hH K χ ψ hψ₀ hψ).1.1
  let μ := fun v => Classical.choice (hμ v)
  obtain ⟨D⟩ := nonempty_heckeArchData hH χ ψ hψ₀ hψ
  obtain ⟨σ, Λ₁, Λd, S, hm₁, hmd, hp, -, hfe⟩ :=
    (hH K χ ψ hψ₀ hψ).2 ψf hψf μ D.aR D.haR D.aC D.haC dR D.dR' hdR D.hdR' dC D.dC' hdC
      D.hdC'
  -- The epsilon factor of the functional equation.
  let E : ℂ → ℂ := fun s =>
    (∏ v ∈ S, finiteEpsilon χ ψf μ v s) * heckeInfiniteEpsilon dR dC D.aR D.aC s
  have hfe' : ∀ᶠ s in codiscrete ℂ, Λ₁ s = E s * Λd (1 - s) := hfe
  have hEd : Differentiable ℂ E := by
    refine Differentiable.mul ?_ ?_
    · exact Differentiable.fun_finsetProd fun v _ => finiteEpsilon_differentiable χ ψf μ v
    · unfold heckeInfiniteEpsilon
      refine Differentiable.mul ?_ ?_
      · exact Differentiable.fun_finsetProd fun v _ =>
          LocalFactor.Archimedean.RealCharacterData.differentiable_epsilon _ _ _ _
      · exact Differentiable.fun_finsetProd fun v _ =>
          LocalFactor.Archimedean.ComplexCharacterData.differentiable_epsilon _ _ _ _
  have hE0 : ∀ s, E s ≠ 0 := by
    intro s
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => finiteEpsilon_ne_zero χ ψf μ v s) ?_
    unfold heckeInfiniteEpsilon
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => Units.ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun v _ => Units.ne_zero _)
  let e : ℂ → ℂ := fun s => (E s)⁻¹
  have hed : Differentiable ℂ e := hEd.inv hE0
  -- `Λ` agrees with the completed L-function of the functional equation off a discrete set.
  have hΛ₁ : Λ =ᶠ[codiscrete ℂ] Λ₁ := by
    refine eventuallyEq_codiscrete_of_mul_eq_on_right hmer hm₁
      (nonzeroMeromorphic_heckeInfiniteDenominator dR dC) (a := max σ₀ σ) fun s hs => ?_
    exact (hprod s (lt_of_le_of_lt (le_max_left _ _) hs)).unique
      (hp s (lt_of_le_of_lt (le_max_right _ _) hs)).1
  -- The modified dual completed L-function.
  let Λ' : ℂ → ℂ := fun u =>
    if AnalyticAt ℂ Λ (1 - u) ∧ u.re < 1 - τ then e (1 - u) * Λ (1 - u) else Λd u
  have hΛ'd : ∀ᶠ u in codiscrete ℂ, Λ' u = Λd u := by
    filter_upwards [eventually_codiscrete_one_sub hfe',
      eventually_codiscrete_one_sub hΛ₁] with u hu hu'
    simp only [Λ']
    split_ifs
    · rw [hu', hu, sub_sub_cancel]
      simp only [e]
      rw [← mul_assoc, inv_mul_cancel₀ (hE0 _), one_mul]
    · rfl
  have hmer' : MeromorphicOn Λ' univ := by
    rw [eventually_codiscrete_iff_forall_eventually_nhdsNE] at hΛ'd
    intro x _
    exact (hmd x (mem_univ x)).congr (by
      filter_upwards [hΛ'd x] with u hu
      exact hu.symm)
  refine ⟨Λ', e, ?_, hed, ?_⟩
  · refine ⟨hmer', max σ (1 - τ), D.dR', D.dC', D.hdR', D.hdC', fun s hs => ?_⟩
    have hs' : Λ' s = Λd s := by
      simp only [Λ']
      split_ifs with h
      · exact absurd (lt_of_le_of_lt (le_max_right _ _) hs) (not_lt.mpr h.2.le)
      · rfl
    rw [hs']
    exact (hp s (lt_of_le_of_lt (le_max_left _ _) hs)).2
  · intro z hz hΛz
    have hev : ∀ᶠ u in 𝓝 (1 - z), Λ' u = e (1 - u) * Λ (1 - u) := by
      have hcont : Tendsto (fun u : ℂ => 1 - u) (𝓝 (1 - z)) (𝓝 z) := by
        exact (by fun_prop : Continuous fun u : ℂ => 1 - u).tendsto' (1 - z) z
          (sub_sub_cancel 1 z)
      have hre : (1 - z).re < 1 - τ := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      filter_upwards [hcont.eventually hΛz.eventually_analyticAt,
        (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hre] with u hu hu'
      simp only [Λ']
      split_ifs with h
      · rfl
      · exact absurd ⟨hu, hu'⟩ h
    have han : AnalyticAt ℂ (fun u => e (1 - u) * Λ (1 - u)) (1 - z) := by
      have h1 : AnalyticAt ℂ (fun u : ℂ => 1 - u) (1 - z) := analyticAt_const.sub analyticAt_id
      refine AnalyticAt.mul ?_ ?_
      · exact (hed.analyticAt (1 - (1 - z))).comp h1
      · refine AnalyticAt.comp ?_ h1
        rwa [sub_sub_cancel]
    refine ⟨han.congr (hev.mono fun u hu => hu.symm), ?_⟩
    rw [hev.self_of_nhds, sub_sub_cancel]

end Langlands.Global
