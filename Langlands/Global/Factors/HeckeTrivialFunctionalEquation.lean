import Langlands.Automorphic.AssociatedAdditiveInputs
import Langlands.Global.Factors.HeckeCompletedLFunction
import Langlands.Global.Factors.HeckeFunctionalEquationProof
import Langlands.Global.Factors.HeckeTrivialEpsilonCovolume

/-! # The completed functional equation of the trivial Hecke character -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.HeckeFunctionalEquation

open NumberField CompletionPadic Filter MeasureTheory
open LocalFactor.Archimedean
open FunctionalEquationComparison FunctionalEquationComparison.RelativeWeilEngine
open scoped BigOperators Classical NumberField

universe u

variable (K : Type u) [Field K] [NumberField K]

/-- The trivial character has a completed L-function with a nonzero meromorphic germ.
    Its reflection scalar is entire and nonvanishing, with value at zero given by the
    integer-lattice covolume for real Lebesgue and twice complex Lebesgue measure. -/
def HeckeTrivialFunctionalEquationStatement : Prop :=
  ∃ (Λ E : ℂ → ℂ), (1 : HeckeCharacter K).IsCompletedLFunction Λ ∧
    NonzeroMeromorphic Λ ∧ Differentiable ℂ E ∧ (∀ s, E s ≠ 0) ∧
    E 0 = ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K *
      ZLattice.covolume (E := mixedEmbedding.mixedSpace K) (mixedEmbedding.idealLattice K
        (Hecke.latticeIdeal (0 : FinitePlace K →₀ ℤ))) : ℝ) ∧
    ∀ᶠ s in codiscrete ℂ, Λ s = E s * Λ (1 - s)

theorem heckeTrivialFunctionalEquation : HeckeTrivialFunctionalEquationStatement K := by
  classical
  let ψ := standardGlobalAdditiveCharacter K
  have hψ₀ : ∃ x : Adeles K, ψ x ≠ 1 := by
    by_contra! h
    exact ψ.nontrivial (DFunLike.ext _ _ h)
  have hψ := standardGlobalAdditiveCharacter_diagonal K
  obtain ⟨⟨hfin, hreal, hcpx⟩, hglob⟩ :=
    heckeGlobalFunctionalEquation_proof K (1 : HeckeCharacter K) ψ hψ₀ hψ
  have hOneInv : (1 : HeckeCharacter K)⁻¹ = 1 := by
    apply ContinuousMonoidHom.ext
    intro x
    change (1 : ℂˣ)⁻¹ = 1
    exact inv_one
  rw [hOneInv] at hglob
  choose ψf hψf hμ using hfin
  choose aR haR using fun v : {v : InfinitePlace K // v.IsReal} => (hreal v.1 v.2).1
  choose aC haC using fun v : {v : InfinitePlace K // v.IsComplex} => (hcpx v.1 v.2).1
  let μ := fun v => Classical.choice (hμ v)
  let dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData :=
    fun _ => trivialRealCharacterData
  let dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData :=
    fun _ => trivialComplexCharacterData
  have hdR : ∀ v, IsRealCharacterPresentation v.2 ((1 : HeckeCharacter K).infiniteComponent v.1)
      (dR v) := fun v => isRealCharacterPresentation_trivial v.2
  have hdC : ∀ v, IsComplexCharacterPresentation v.2 ((1 : HeckeCharacter K).infiniteComponent v.1)
      (dC v) := fun v => isComplexCharacterPresentation_trivial v.2
  have hG := hglob ψf hψf μ aR haR aC haC dR dR hdR hdR dC dC hdC hdC
  dsimp only at hG
  obtain ⟨σ, Λ, Λdual, S, hΛ, hΛdual, hprod, hS, hFE⟩ := hG
  let Δ := heckeInfiniteDenominator dR dC
  have hΔ : NonzeroMeromorphic Δ := nonzeroMeromorphic_heckeInfiniteDenominator dR dC
  have hΛm : Meromorphic Λ := fun s => hΛ s trivial
  have hΛdualm : Meromorphic Λdual := fun s => hΛdual s trivial
  have hprodEq : MeromorphicEq (Λdual * Δ) (Λ * Δ) :=
    eq_on_halfplane_meromorphicEq (hΛdualm.mul hΔ.1) (hΛm.mul hΔ.1) fun s hs =>
      (hprod s hs).2.unique (hprod s hs).1
  have hsame : MeromorphicEq Λdual Λ := by
    intro s
    filter_upwards [hprodEq s, hΔ.eventually_ne_zero s] with t ht he
    exact mul_right_cancel₀ he ht
  obtain ⟨σ', hnonzero⟩ := HeckeEulerProduct.exists_hasProd_lFactor (1 : HeckeCharacter K)
  have hΛnz : NonzeroMeromorphic Λ := by
    refine nonzeroMeromorphic_of_ne_zero_halfPlane hΛm (max σ σ') fun s hs => ?_
    obtain ⟨L, hL, hLprod⟩ := hnonzero s ((le_max_right _ _).trans_lt hs)
    have he := (hprod s ((le_max_left _ _).trans_lt hs)).1.unique hLprod
    exact left_ne_zero_of_mul (he.trans_ne hL)
  obtain ⟨Sψ, hSψ⟩ := exists_finset_additiveConductor_eq_zero ψ hψ ψf hψf aR haR aC haC
  let E := trivialHeckeEpsilon ψf μ aR aC (S ∪ Sψ)
  have hE (s : ℂ) : trivialHeckeEpsilon ψf μ aR aC S s = E s := by
    unfold E trivialHeckeEpsilon
    congr 1
    exact Finset.prod_subset Finset.subset_union_left fun v _ hv => hS v hv s
  have hEd : Differentiable ℂ E := by
    unfold E trivialHeckeEpsilon heckeInfiniteEpsilon
    refine (Differentiable.fun_finsetProd (fun v _ => finiteEpsilon_differentiable 1 ψf μ v)).mul
      (Differentiable.mul ?_ ?_)
    · exact Differentiable.fun_finsetProd fun v _ =>
        RealCharacterData.differentiable_epsilon _ _ _ _
    · exact Differentiable.fun_finsetProd fun v _ =>
        ComplexCharacterData.differentiable_epsilon _ _ _ _
  have hEnz (s : ℂ) : E s ≠ 0 := by
    unfold E trivialHeckeEpsilon heckeInfiniteEpsilon
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => finiteEpsilon_ne_zero 1 ψf μ v s)
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => Units.ne_zero _)
        (Finset.prod_ne_zero_iff.mpr fun v _ => Units.ne_zero _))
  refine ⟨Λ, E, ⟨hΛ, σ, dR, dC, hdR, hdC, fun s hs => (hprod s hs).1⟩,
    hΛnz, hEd, hEnz, ?_, ?_⟩
  · exact heckeTrivialEpsilonCovolume ψf μ aR aC ψ hψ hψf haR haC (S ∪ Sψ)
      (fun v hv => hSψ v (fun h => hv (Finset.mem_union_right S h)))
  · change ∀ᶠ s in codiscrete ℂ, Λ s = trivialHeckeEpsilon ψf μ aR aC S s * Λdual (1 - s) at hFE
    filter_upwards [hFE, eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr hsame.reflect]
      with s hs hsd
    rwa [hE s, hsd] at hs

end Langlands.Global.HeckeFunctionalEquation
