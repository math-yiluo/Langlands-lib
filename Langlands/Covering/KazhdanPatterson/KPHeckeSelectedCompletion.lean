import Langlands.Covering.KazhdanPatterson.KPCompletedSphericalBridge
import Langlands.Global.Factors.HeckeEpsilonProduct
import Langlands.Global.Factors.HeckeFunctionalEquationProof

/-! # The selected Euler quotient with the Tate epsilon multiplier -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField hiding FinitePlace InfinitePlace
open Langlands.Global Langlands.HarmonicAnalysis
open Langlands.Global.CompletionPadic Langlands.Global.HeckeFunctionalEquation
open Langlands.LocalFactor.Archimedean Langlands.LocalFactor.PadicAbelian
open FunctionalEquationComparison.RelativeWeilEngine Filter
open scoped BigOperators Classical NNReal

universe u

variable {K : Type u} [Field K] [NumberField K]
  (ψf : ∀ v : FinitePlace K,
    @UnitaryAdditiveCharacter (padicField v).Carrier _ (topologicalData v).topology)
  (μ : ∀ v : FinitePlace K, SelfDualHaar (topologicalData v) (ψf v))
  (aR : {v : InfinitePlace K // v.IsReal} → ℝˣ)
  (aC : {v : InfinitePlace K // v.IsComplex} → ℂˣ)

/-- The product of Tate epsilon factors over the selected finite places and
all infinite places, for the supplied local additive and multiplicative data. -/
def kpSelectedHeckeEpsilon (χ : HeckeCharacter K) (S : Finset (FinitePlace K))
    (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData) (z : ℂ) : ℂ :=
  (∏ v ∈ S, finiteEpsilon χ ψf μ v z) * heckeInfiniteEpsilon dR dC aR aC z

theorem differentiable_kpSelectedHeckeEpsilon (χ : HeckeCharacter K) (S : Finset (FinitePlace K))
    (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData) :
    Differentiable ℂ (kpSelectedHeckeEpsilon ψf μ aR aC χ S dR dC) := by
  unfold kpSelectedHeckeEpsilon heckeInfiniteEpsilon
  exact (Differentiable.fun_finsetProd (fun v _ => finiteEpsilon_differentiable χ ψf μ v)).mul
    ((Differentiable.fun_finsetProd fun v _ => (dR v).differentiable_epsilon _ _ _).mul
      (Differentiable.fun_finsetProd fun v _ => (dC v).differentiable_epsilon _ _ _))

/-- One can choose the completed L-functions with both Tate's functional
equation using the selected epsilon product and the partial spherical
comparison using the prescribed archimedean presentations. -/
def KPHeckeSelectedCompletionStatement (ψ : UnitaryAdditiveCharacter (Adeles K)) : Prop :=
  (∀ x : K, ψ (diagonal K x) = 1) →
  (∀ v, IsFiniteAdditiveComponent ψ v (ψf v)) →
  (∀ v, IsRealAdditiveComponent ψ v.1 v.2 (aR v)) →
  (∀ v, IsComplexAdditiveComponent ψ v.1 v.2 (aC v)) →
  ∀ (χ : HeckeCharacter K) (S : Finset (FinitePlace K)) (β : ℝ),
    (∀ x : Ideles K, ‖(χ.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ β) →
    (∀ v ∉ S, (topologicalData v).additiveConductor (ψf v) = 0 ∧
      (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0) →
    ∀ (dR dR' : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
      (dC dC' : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData),
      (∀ v, IsRealCharacterPresentation v.2 (χ.infiniteComponent v.1) (dR v)) →
      (∀ v, IsRealCharacterPresentation v.2 (χ⁻¹.infiniteComponent v.1) (dR' v)) →
      (∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v)) →
      (∀ v, IsComplexCharacterPresentation v.2 (χ⁻¹.infiniteComponent v.1) (dC' v)) →
    ∃ (Λ Λ' : ℂ → ℂ) (B : ℝ), χ.IsCompletedLFunction Λ ∧ χ⁻¹.IsCompletedLFunction Λ' ∧
      (∀ᶠ z in codiscrete ℂ, Λ z = kpSelectedHeckeEpsilon ψf μ aR aC χ S dR dC z * Λ' (1 - z)) ∧
      ∀ z, B < z.re →
        let D := kpSphericalComplementDenominator χ dR dC S
        Λ (z + 1) * kpPartialSphericalFactor χ S z = Λ z * (D z / D (z + 1))

theorem kpHeckeSelectedCompletion (ψ : UnitaryAdditiveCharacter (Adeles K)) :
    KPHeckeSelectedCompletionStatement ψf μ aR aC ψ := by
  intro hdiag hf hR hC χ S β hχ hS dR dR' dC dC' hdR hdR' hdC hdC'
  have hψ : ∃ x : Adeles K, ψ x ≠ 1 := by
    by_contra! h
    exact ψ.nontrivial (DFunLike.ext _ _ h)
  obtain ⟨σ, Λ, Λ', T, hΛ, hΛ', hprod, hT, hFE⟩ :=
    (heckeGlobalFunctionalEquation_proof K χ ψ hψ hdiag).2
      ψf hf μ aR hR aC hC dR dR' hdR hdR' dC dC' hdC hdC'
  obtain ⟨B, hB⟩ := kpPartialSphericalFactor_completion_of_hasProd hχ
    (fun z hz => (hprod z hz).1)
  refine ⟨Λ, Λ', B, ⟨hΛ, σ, dR, dC, hdR, hdC, fun z hz => (hprod z hz).1⟩,
    ⟨hΛ', σ, dR', dC', hdR', hdC', fun z hz => (hprod z hz).2⟩, ?_,
    fun z hz => (hB S z hz).2⟩
  have hSε : ∀ v ∉ S, ∀ z, finiteEpsilon χ ψf μ v z = 1 := fun v hv z =>
    epsilon_eq_one_of_conductors_eq_zero (topologicalData v)
      (χ.finiteComponent v) (ψf v) (μ v) (hS v hv).2 (hS v hv).1 z
  change ∀ᶠ z in codiscrete ℂ, Λ z =
    kpSelectedHeckeEpsilon ψf μ aR aC χ T dR dC z * Λ' (1 - z) at hFE
  filter_upwards [hFE] with z hz
  unfold kpSelectedHeckeEpsilon at hz ⊢
  rwa [← finiteGlobalEpsilon_eq_prod χ ψf μ S hSε,
    finiteGlobalEpsilon_eq_prod χ ψf μ T hT]

end Langlands.KazhdanPatterson
