import Langlands.Covering.KazhdanPatterson.KPHeckeEpsilonConductorShift
import Langlands.Global.Factors.HeckeFunctionalEquationProof

/-! # The paired Tate epsilon product -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField hiding FinitePlace InfinitePlace
open Langlands.Global Langlands.HarmonicAnalysis
open Langlands.Global.CompletionPadic Langlands.Global.HeckeFunctionalEquation
open Langlands.LocalFactor.Archimedean Langlands.LocalFactor.PadicAbelian
open FunctionalEquationComparison FunctionalEquationComparison.RelativeWeilEngine
open Filter _root_.Topology
open scoped BigOperators Classical

universe u

private theorem completedGerms_eq_of_finiteProduct
    {ι : Type u} {l : ι → ℂ → ℂ} {L M D : ℂ → ℂ} {σ τ : ℝ}
    (hL : MeromorphicOn L Set.univ) (hM : MeromorphicOn M Set.univ)
    (hD : NonzeroMeromorphic D)
    (hpL : ∀ s : ℂ, σ < s.re → HasProd (fun v => l v s) (L s * D s))
    (hpM : ∀ s : ℂ, τ < s.re → HasProd (fun v => l v s) (M s * D s)) :
    MeromorphicEq L M := by
  have h : MeromorphicEq (L * D) (M * D) :=
    eq_on_halfplane_meromorphicEq (σ := max σ τ)
      ((show Meromorphic L from fun s => hL s trivial).mul hD.1)
      ((show Meromorphic M from fun s => hM s trivial).mul hD.1)
      (fun s hs => (hpL s ((le_max_left _ _).trans_lt hs)).unique
        (hpM s ((le_max_right _ _).trans_lt hs)))
  intro s
  filter_upwards [h s, hD.eventually_ne_zero s] with z he hn
  exact mul_right_cancel₀ hn he

variable {K : Type u} [Field K] [NumberField K]

variable
  (ψf : ∀ v : FinitePlace K,
    @UnitaryAdditiveCharacter (padicField v).Carrier _ (topologicalData v).topology)
  (μ : ∀ v : FinitePlace K, SelfDualHaar (topologicalData v) (ψf v))
  (aR : {v : InfinitePlace K // v.IsReal} → ℝˣ)
  (aC : {v : InfinitePlace K // v.IsComplex} → ℂˣ)

private theorem selectedEpsilon_differentiable (χ : HeckeCharacter K)
    (S : Finset (FinitePlace K))
    (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData) :
    Differentiable ℂ (fun s =>
      (∏ v ∈ S, finiteEpsilon χ ψf μ v s) * heckeInfiniteEpsilon dR dC aR aC s) := by
  unfold heckeInfiniteEpsilon
  exact (Differentiable.fun_finsetProd (fun v _ => finiteEpsilon_differentiable χ ψf μ v)).mul
    ((Differentiable.fun_finsetProd fun v _ => (dR v).differentiable_epsilon _ _ _).mul
      (Differentiable.fun_finsetProd fun v _ => (dC v).differentiable_epsilon _ _ _))

/-- For a Hecke character and its inverse, the product of the Tate epsilon
factors at opposite parameters is the squared Haar covolume times the
multiplicative conductor norm. -/
def KPHeckePairedEpsilonStatement (ψ : UnitaryAdditiveCharacter (Adeles K)) : Prop :=
  (∀ x : K, ψ (diagonal K x) = 1) →
  (∀ v, IsFiniteAdditiveComponent ψ v (ψf v)) →
  (∀ v, IsRealAdditiveComponent ψ v.1 v.2 (aR v)) →
  (∀ v, IsComplexAdditiveComponent ψ v.1 v.2 (aC v)) →
  ∀ (χ : HeckeCharacter K) (S : Finset (FinitePlace K)),
    (∀ v ∉ S, (topologicalData v).additiveConductor (ψf v) = 0 ∧
      (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0) →
    ∀ (dR dR' : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
      (dC dC' : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData),
      (∀ v, IsRealCharacterPresentation v.2 (χ.infiniteComponent v.1) (dR v)) →
      (∀ v, IsRealCharacterPresentation v.2 (χ⁻¹.infiniteComponent v.1) (dR' v)) →
      (∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v)) →
      (∀ v, IsComplexCharacterPresentation v.2 (χ⁻¹.infiniteComponent v.1) (dC' v)) →
    ∀ s : ℂ,
      let E (z : ℂ) :=
        (∏ v ∈ S, finiteEpsilon χ ψf μ v z) * heckeInfiniteEpsilon dR dC aR aC z
      let Edual (z : ℂ) :=
        (∏ v ∈ S, finiteEpsilon χ⁻¹ ψf μ v z) * heckeInfiniteEpsilon dR' dC' aR aC z
      E s * Edual (-s) = (kpSelectedPlaceCovolume K : ℂ) ^ 2 * kpSelectedConductorNorm χ S

set_option maxHeartbeats 850000 in
theorem kpHeckePairedEpsilon (ψ : UnitaryAdditiveCharacter (Adeles K)) :
    KPHeckePairedEpsilonStatement ψf μ aR aC ψ := by
  intro hdiag hf hR hC χ S hS dR dR' dC dC' hdR hdR' hdC hdC' s
  have hψ : ∃ x : Adeles K, ψ x ≠ 1 := by
    by_contra! h
    exact ψ.nontrivial (DFunLike.ext _ _ h)
  obtain ⟨σ, L, Ldual, S₁, hL, hLdual, hprod, hS₁, hFE⟩ :=
    (heckeGlobalFunctionalEquation_proof K χ ψ hψ hdiag).2
      ψf hf μ aR hR aC hC dR dR' hdR hdR' dC dC' hdC hdC'
  have hinv : (χ⁻¹)⁻¹ = χ := by
    apply ContinuousMonoidHom.ext
    intro x
    change (χ x)⁻¹⁻¹ = χ x
    exact inv_inv _
  have hdR'' : ∀ v, IsRealCharacterPresentation v.2 (((χ⁻¹)⁻¹).infiniteComponent v.1)
      (dR v) := by rw [hinv]; exact hdR
  have hdC'' : ∀ v, IsComplexCharacterPresentation v.2 (((χ⁻¹)⁻¹).infiniteComponent v.1)
      (dC v) := by rw [hinv]; exact hdC
  obtain ⟨τ, Mdual, M, S₂, hMdual, hM, hprod', hS₂, hFE'⟩ :=
    (heckeGlobalFunctionalEquation_proof K χ⁻¹ ψ hψ hdiag).2
      ψf hf μ aR hR aC hC dR' dR hdR' hdR'' dC' dC hdC' hdC''
  simp only [hinv] at hprod'
  have hcompare : MeromorphicEq M L :=
    completedGerms_eq_of_finiteProduct hM hL (nonzeroMeromorphic_heckeInfiniteDenominator dR dC)
      (fun z hz => (hprod' z hz).2) (fun z hz => (hprod z hz).1)
  have hcompareDual : MeromorphicEq Ldual Mdual :=
    completedGerms_eq_of_finiteProduct hLdual hMdual
      (nonzeroMeromorphic_heckeInfiniteDenominator dR' dC')
      (fun z hz => (hprod z hz).2) (fun z hz => (hprod' z hz).1)
  obtain ⟨ρ, hnonzero⟩ := HeckeEulerProduct.exists_hasProd_lFactor χ
  have hLnz : NonzeroMeromorphic L := by
    refine nonzeroMeromorphic_of_ne_zero_halfPlane (fun z => hL z trivial) (max σ ρ) ?_
    intro z hz
    obtain ⟨P, hP, hp⟩ := hnonzero z ((le_max_right _ _).trans_lt hz)
    exact left_ne_zero_of_mul
      (((hprod z ((le_max_left _ _).trans_lt hz)).1.unique hp).trans_ne hP)
  have hcond (v : FinitePlace K) :
      (topologicalData v).multiplicativeConductor (χ⁻¹.finiteComponent v) =
        (topologicalData v).multiplicativeConductor (χ.finiteComponent v) := by
    exact (congrArg (topologicalData v).multiplicativeConductor
      (HeckeCharacter.finiteComponent_inv χ v)).trans
        (multiplicativeConductor_inv_eq (topologicalData v) (χ.finiteComponent v))
  have hSχ : ∀ v ∉ S, ∀ z, finiteEpsilon χ ψf μ v z = 1 := fun v hv z =>
    epsilon_eq_one_of_conductors_eq_zero (topologicalData v)
      (χ.finiteComponent v) (ψf v) (μ v) (hS v hv).2 (hS v hv).1 z
  have hSχ' : ∀ v ∉ S, ∀ z, finiteEpsilon χ⁻¹ ψf μ v z = 1 := fun v hv z =>
    epsilon_eq_one_of_conductors_eq_zero (topologicalData v)
      (χ⁻¹.finiteComponent v) (ψf v) (μ v) ((hcond v).trans (hS v hv).2) (hS v hv).1 z
  let E (z : ℂ) := (∏ v ∈ S, finiteEpsilon χ ψf μ v z) * heckeInfiniteEpsilon dR dC aR aC z
  let Edual (z : ℂ) :=
    (∏ v ∈ S, finiteEpsilon χ⁻¹ ψf μ v z) * heckeInfiniteEpsilon dR' dC' aR aC z
  have hforward : MeromorphicEq L (fun z => E z * Ldual (1 - z)) := by
    apply meromorphicEq_of_codiscrete
    filter_upwards [hFE] with z hz
    unfold E
    rwa [← finiteGlobalEpsilon_eq_prod χ ψf μ S hSχ,
      finiteGlobalEpsilon_eq_prod χ ψf μ S₁ hS₁]
  have hbackward : MeromorphicEq Mdual (fun z => Edual z * M (1 - z)) := by
    apply meromorphicEq_of_codiscrete
    filter_upwards [hFE'] with z hz
    unfold Edual
    rwa [← finiteGlobalEpsilon_eq_prod χ⁻¹ ψf μ S hSχ',
      finiteGlobalEpsilon_eq_prod χ⁻¹ ψf μ S₂ hS₂]
  have hpair : MeromorphicEq (fun z => E z * Edual (1 - z)) (fun _ => 1) := by
    intro w
    filter_upwards [hforward w, hcompareDual.reflect w, hbackward.reflect w, hcompare w,
      hLnz.eventually_ne_zero w] with z h₁ h₂ h₃ h₄ hz
    apply mul_right_cancel₀ hz
    calc
      (E z * Edual (1 - z)) * L z = E z * (Edual (1 - z) * M (1 - (1 - z))) := by
        rw [sub_sub_cancel, h₄, mul_assoc]
      _ = E z * Ldual (1 - z) := by rw [← h₃, ← h₂]
      _ = 1 * L z := by rw [← h₁, one_mul]
  have heq : E s * Edual (1 - s) = 1 := by
    have hcontinuity : Continuous (fun z => E z * Edual (1 - z)) :=
      (selectedEpsilon_differentiable ψf μ aR aC χ S dR dC).continuous.mul
        ((selectedEpsilon_differentiable ψf μ aR aC χ⁻¹ S dR' dC').continuous.comp
          (continuous_const.sub continuous_id))
    exact tendsto_nhds_unique hcontinuity.continuousAt.continuousWithinAt.tendsto
      (tendsto_const_nhds.congr' (hpair s).symm)
  have hnorm : kpSelectedConductorNorm χ⁻¹ S = kpSelectedConductorNorm χ S :=
    Finset.prod_congr rfl fun v _ => by rw [hcond v]
  have hshift := kpHeckeEpsilonConductorShift ψf μ aR aC ψ hdiag hf hR hC
    S (fun v hv => (hS v hv).1) χ⁻¹ dR' dC' (-s)
  change Edual (-s + 1) * ((kpSelectedPlaceCovolume K : ℂ) ^ 2 *
    kpSelectedConductorNorm χ⁻¹ S) = Edual (-s) at hshift
  rw [hnorm, neg_add_eq_sub] at hshift
  change E s * Edual (-s) = _
  rw [← hshift, ← mul_assoc, heq, one_mul]

end Langlands.KazhdanPatterson
