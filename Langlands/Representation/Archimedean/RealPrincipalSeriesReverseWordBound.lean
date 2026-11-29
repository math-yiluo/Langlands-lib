import Langlands.Analysis.PolynomialFiltrationWordBound
import Langlands.Representation.Archimedean.RealBanachProfileApproximation
import Langlands.Representation.Archimedean.RealPrincipalSeriesReverseDegreeBound
import Langlands.Representation.Archimedean.RealSmoothSurjectivityComparison
import Langlands.Representation.Archimedean.SmoothHilbertTransposePairingReduction

/-! # Continuous smooth extension of a real principal-series embedding -/

noncomputable section

open Langlands.GeneralLinear Langlands.LocalFactor.Archimedean MeasureTheory
open Langlands.Global.RankinSelbergGlobal
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open DerivativeSmoothVectors OrthogonalFinitePolynomial RealStandardCompactBanach
open SmoothCasselmanWallachBound Langlands.Analysis.PolynomialFiltrationWordBound

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) (ds : List RealBlock) : NormedAddCommGroup (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedAddCommGroup

private local instance (n : ℕ) (ds : List RealBlock) : NormedSpace ℂ (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedSpace

universe uV uE

local notation "G" n:max => Langlands.GeneralLinear n ℝ
local notation "K" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "I" n:max => matrixModel ℝ n
local notation "M" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "KF" n:max ds:max => kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)
local notation "D" n:max R:max => DerivativeSmoothVectors (I n) R
local notation:max "ε" n:max R:max => derivativeCLM (I n) R []
local notation "P" rank:max ds:max => RealStandardCompactBanach.representation (n := rank) ds

set_option maxHeartbeats 650000 in
/-- A compact and Lie map from an admissible Banach realization to a scalar principal series
satisfies a reverse word bound and extends to the genuine smooth carriers. -/
def RealPrincipalSeriesReverseWordBoundStatement : Prop :=
  RealStandardCompactDirac.RealStandardCompactDiracStatement → RealPrincipalSeriesWordBoundStatement.{uE} →
  ∀ (r : ℕ) (cs : List RealCharacterData), cs.length = r + 1 →
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (K (r + 1)) V)
      (π : (ℂ ⊗[ℝ] M (r + 1)) →ₗ⁅ℂ⁆ Module.End ℂ V)
      (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (R : G (r + 1) →* (E →L[ℂ] E)) (a : V ≃ₗ[ℂ] smoothKFinite ℝ (r + 1) R)
      (B : V →ₗ[ℂ] KF (r + 1) (cs.map RealBlock.character)),
      IsRealGKModule (r + 1) ρ π → IsAdmissibleGKModule ρ → IsContinuousRepresentation R →
      IsSmoothGKIntertwiner ℝ (r + 1) R ρ π ((smoothKFinite ℝ (r + 1) R).subtype.comp a.toLinearMap) →
      IsRealStandardEmbedding (r + 1) ρ π (cs.map RealBlock.character) B →
      let ds := cs.map RealBlock.character
      let j := RealStandardCompactBanach.compactFiniteEquiv (n := r + 1) ds
      (∃ (S : Finset (List (M (r + 1)))) (C : ℝ), 0 ≤ C ∧ ∀ v : V,
        ‖compactFiniteProfile ds (B v)‖ ≤ C *
          ∑ w ∈ S, ‖derivativeCLM (I (r + 1)) R w (a v).val‖) ∧
      ∃ J : D (r + 1) R →L[ℂ] D (r + 1) (P (r + 1) ds),
        (∀ g w, J (DerivativeSmoothVectors.representation (I (r + 1)) R g w) =
          DerivativeSmoothVectors.representation (I (r + 1)) (P (r + 1) ds) g (J w)) ∧
        (∀ v : V, J (a v).val = (j (B v)).val) ∧
        (Function.Injective B → Function.Injective J)

set_option maxHeartbeats 1500000 in
theorem realPrincipalSeriesReverseWordBound : RealPrincipalSeriesReverseWordBoundStatement.{uV,uE} := by
  intro hDirac hForward r cs hcs V _ _ ρ π E _ _ _ R a B hgk hadm hR ha hB ds j
  classical
  let n := r + 1
  let α : V →ₗ[ℂ] D n R := (smoothKFinite ℝ n R).subtype.comp a.toLinearMap
  let a₀ := (ε n R).toLinearMap.comp α
  have hα : Function.Injective α := Subtype.val_injective.comp a.injective
  have ha₀ : Function.Injective a₀ := (derivativeCLM_nil_injective ℝ n R).comp hα
  let : NormedAddCommGroup V := NormedAddCommGroup.induced V E a₀ ha₀
  let : NormedSpace ℂ V := NormedSpace.induced ℂ V E a₀
  have hdα : DenseRange α := by
    change Dense (Set.range α)
    rw [show Set.range α = (smoothKFinite ℝ n R : Set (D n R)) by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        exact (a v).prop
      · intro hy
        obtain ⟨v, hv⟩ := a.surjective ⟨y, hy⟩
        exact ⟨v, congrArg Subtype.val hv⟩]
    exact realSmoothCompactFiniteDensity n E R hR
  have hd : DenseRange a₀ := (denseRange_derivativeCLM_nil ℝ n R hR).comp hdα (ε n R).continuous
  obtain ⟨C, d, hC, hDegree⟩ := realPrincipalSeriesReverseDegreeBound hDirac hForward r cs hcs
    V ρ π E R α B hgk hadm hR hα ha hd hB
  obtain ⟨Γ, A, hA, hApprox⟩ := realBanachProfileApproximation n (Nat.succ_pos r)
    V ρ π E R α ds B hgk hR ha hB
  let F := (compactFiniteProfile ds).comp B
  let W (N : ℕ) : Submodule ℂ V := (continuousDegree n N).comap F
  let L (X : M n) := π (1 ⊗ₜ[ℝ] X)
  have hMono : Monotone W := fun _ _ hij _ hv =>
    mem_continuousDegree.mpr (RealKTypeCount.degreeLE_mono hij (mem_continuousDegree.mp hv))
  have hCover (v : V) : ∃ N, v ∈ W N := by
    obtain ⟨N, hN⟩ := RealKTypeCount.exists_mem_layer_degreeLE (realStandardModule_le_principalSeries n ds) (B v)
    exact ⟨N, mem_continuousDegree.mpr hN⟩
  obtain ⟨S, C', hC', hBound⟩ := polynomialFiltrationWordBound V C(K n, ℂ) W F
    (M n) Γ L C A d hC hA hMono hCover hDegree hApprox
  have hWord (Xs : List (M n)) (v : V) :
      ‖applyWord L Xs v‖ = ‖derivativeCLM (I n) R Xs (α v)‖ := by
    change ‖(ε n R) (α (gkWord π Xs v))‖ = _
    rw [map_gkWord π R α ha.2, derivativeCLM_nil_operatorWord]
  have hEstimate (v : V) : ‖F v‖ ≤ C' * ∑ Xs ∈ S, ‖derivativeCLM (I n) R Xs (α v)‖ := by
    simpa only [hWord] using hBound v
  refine ⟨⟨S, C', hC', hEstimate⟩, ?_⟩
  let i : KF n ds →ₗ[ℂ] D n (P n ds) :=
    (smoothKFinite ℝ n (P n ds)).subtype.comp j.toLinearMap
  let b := i.comp B
  have hi := RealStandardCompactBanach.isSmoothGKIntertwiner_compactFiniteEquiv (n := n) ds
  have hb : IsSmoothGKIntertwiner ℝ n (P n ds) ρ π b := by
    constructor
    · intro k v
      have he := hB.1 (RealPrincipalSeriesHilbert.orthogonalCompactEquiv n k) v
      change (B (ρ k v)).val = Whittaker.rightTranslation ℂ (G n) (Unitary.toUnits k) (B v).val at he
      have hk : B (ρ k v) = realStandardRep n ds k (B v) :=
        Subtype.ext (he.trans (realStandardRep_apply_coe n ds k (B v)).symm)
      change i (B (ρ k v)) = _
      rw [hk]
      exact hi.1 k (B v)
    · intro X v
      have hX : B (π (1 ⊗ₜ[ℝ] X) v) = realStandardLie n ds (1 ⊗ₜ[ℝ] X) (B v) :=
        Subtype.ext ((hB.2 X v).trans (realStandardLie_one_tmul_apply_coe n ds X (B v)).symm)
      change i (B (π (1 ⊗ₜ[ℝ] X) v)) = _
      rw [hX]
      exact hi.2 X (B v)
  have hE (v : V) : ‖(ε n (P n ds)) (b v)‖ = ‖F v‖ := by
    rw [derivativeCLM_apply, iteratedLieDerivative_nil]
    change ‖(toSmooth (I n) (P n ds) (derivativeEquiv ds ⟨(B v).val, (B v).prop.1⟩)).val‖ = _
    rw [toSmooth_derivativeEquiv]
    rfl
  have hP := RealStandardCompactBanach.isContinuousRepresentation (n := n) ds
  obtain ⟨J, ⟨hJG, hJ⟩, _⟩ := realSmoothIntertwinerWordExtension n V ρ π E R _ (P n ds)
    a b hR hP ha hb ⟨S, C', fun v => (hE v).trans_le (hEstimate v)⟩
  refine ⟨J, hJG, hJ, fun hBInj => ?_⟩
  apply injective_of_injective_smoothKFinite R (P n ds) hR J (fun k => hJG (Unitary.toUnits k))
  intro x y hxy
  obtain ⟨v, rfl⟩ := a.surjective x
  obtain ⟨w, rfl⟩ := a.surjective y
  change J (a v).val = J (a w).val at hxy
  rw [hJ, hJ] at hxy
  exact congrArg a (hBInj ((Subtype.val_injective.comp j.injective) hxy))

end Langlands.Archimedean
