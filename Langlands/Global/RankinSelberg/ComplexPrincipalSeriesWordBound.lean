import Langlands.Global.RankinSelberg.ComplexPrincipalSeriesDegreeBound
import Langlands.Global.RankinSelberg.ComplexStandardCompactShift
import Langlands.Representation.Archimedean.UnitaryNormalizedPeaks
import Langlands.Representation.Archimedean.CompactFiniteAverage
import Langlands.Analysis.PolynomialFiltrationWordBound

/-! # A finite derivative bound on compact-finite complex standard vectors -/

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Operator TensorProduct
open scoped Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open UnitaryFinitePolynomial DerivativeSmoothVectors
open Langlands.Analysis.PolynomialFiltrationWordBound

universe uE

variable {n : ℕ}

local notation "G" n:max => Langlands.GeneralLinear n ℂ
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "M" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "V" n:max ds:max => Automorphic.complexStandardKFinite n ds
local notation "D" n:max R:max => DerivativeSmoothVectors (matrixModel ℂ n) R
local notation:max "R₀" n:max ds:max => ComplexStandardCompactBanach.representation (n := n) ds

private theorem standardProfileApproximation (n : ℕ) (hn : 0 < n) :
    ∃ (Γ : Finset (M n)) (B : ℝ), 0 ≤ B ∧
      ∀ (ds : List ComplexCharacterData) (t : ℕ), 0 < t →
        ∃ A : Module.End ℂ (V n ds),
          (∀ v, compactFiniteProfile ds (A v) ∈ continuousDegree n (t ^ 4)) ∧
          (∀ N v, compactFiniteProfile ds v ∈ continuousDegree n N →
            compactFiniteProfile ds (A v) ∈ continuousDegree n N) ∧
          (∀ X ∈ Γ, ∀ v, A (standardDirection ds X v) = standardDirection ds X (A v)) ∧
          ∀ v, ‖compactFiniteProfile ds (A v - v)‖ ≤ B / (t : ℝ) *
            (‖compactFiniteProfile ds v‖ + ∑ X ∈ Γ, ‖compactFiniteProfile ds (standardDirection ds X v)‖) := by
  let μ := Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n
  let : μ.IsInvInvariant := Langlands.Analysis.probabilityInvariantInversion (U n) μ
  obtain ⟨B, hB, hPeaks⟩ := unitaryNormalizedPeaks n μ hn
  obtain ⟨Γ, C, hC, hSkew, hDiff⟩ := complexStandardCompactShift n
  refine ⟨Γ, B * C, mul_nonneg hB hC, fun ds t ht => ?_⟩
  obtain ⟨w, hw, hPos, hMass, hMom, hRight⟩ := hPeaks t ht
  let ρ := complexStandardRep n ds
  let P := compactFiniteProfile (n := n) ds
  have hGK := isComplexGKModule_complexStandardModule n ds
  obtain ⟨A, hA⟩ := CompactFiniteAverage.compactFiniteAverage (U n) μ (V n ds) ρ hGK.1 hGK.2.1 w
  let L := leftConvolution μ w
  have hL (v : V n ds) : P (A v) = L (P v) := by
    apply ContinuousMap.ext
    intro x
    change P (A v) x = leftConvolution μ w (P v) x
    rw [hRight]
    let ℓ := (ContinuousMap.evalCLM ℂ x).toLinearMap.comp P
    simpa only [ℓ, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousMap.evalCLM_apply,
      P, ρ, compactFiniteProfile_rep] using hA v ℓ
  have hCpt (k : U n) (v : V n ds) : A (ρ k v) = ρ k (A v) := by
    apply injective_compactFiniteProfile ds
    apply ContinuousMap.ext
    intro x
    have hp : P (ρ k v) =
        ⟨fun y => P v (y * k), (P v).continuous.comp (continuous_id.mul continuous_const)⟩ :=
      ContinuousMap.ext (fun y => compactFiniteProfile_rep ds v k y)
    change P (A (ρ k v)) x = P (ρ k (A v)) x
    rw [hL, hp]
    change _ = compactFiniteProfile ds (complexStandardRep n ds k (A v)) x
    rw [compactFiniteProfile_rep]
    change _ = P (A v) (x * k)
    rw [hL, leftConvolution_rightTranslate]
  have hLie (X : M n) (hX : star X = -X) (v : V n ds) :
      A (standardDirection ds X v) = standardDirection ds X (A v) := by
    apply injective_compactFiniteProfile ds
    apply ContinuousMap.ext
    intro x
    let ℓ := (ContinuousMap.evalCLM ℂ x).toLinearMap.comp P
    let γ (s : ℝ) := skewExp (s • X) (star_real_smul_of_skew hX s)
    have hγ₀ : γ 0 = 1 := skewExp_zero_smul hX
    have hderiv (q : V n ds →ₗ[ℂ] ℂ) (z : V n ds) :
        HasDerivAt (fun s => q (ρ (γ s) z)) (q (standardDirection ds X z)) 0 := by
      have h : HasDerivAt (fun s => q (ρ (γ s) z))
          (q (ρ (γ 0) (standardDirection ds X z))) 0 := hasDerivAt_skewExp hGK hX q z 0
      rwa [hγ₀, map_one, Module.End.one_apply] at h
    have h₁ : HasDerivAt (fun s => ℓ (A (ρ (γ s) v))) (ℓ (A (standardDirection ds X v))) 0 :=
      hderiv (ℓ.comp A) v
    have h₂ : HasDerivAt (fun s => ℓ (A (ρ (γ s) v))) (ℓ (standardDirection ds X (A v))) 0 := by
      simp_rw [hCpt]
      exact hderiv ℓ (A v)
    exact h₁.unique h₂
  refine ⟨A, fun v => ?_, fun N v hv => ?_, fun X hX v => hLie X (hSkew X hX) v, fun v => ?_⟩
  · rw [show compactFiniteProfile ds (A v) = L (P v) from hL v]
    exact leftConvolution_mem_kernelDegree μ hw (P v)
  · rw [show compactFiniteProfile ds (A v) = L (P v) from hL v]
    exact leftConvolution_mem_inputDegree μ w hv
  · let Q := ‖P v‖ + ∑ X ∈ Γ, ‖P (standardDirection ds X v)‖
    have hQ : 0 ≤ Q := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    change ‖P (A v - v)‖ ≤ B * C / (t : ℝ) * Q
    rw [map_sub, hL]
    have h := norm_leftConvolution_sub_le_of_shift μ hPos hMass (hRight (P v))
      (mul_nonneg hC hQ) (div_nonneg hB (by positivity)) hMom (hDiff ds v)
    exact h.trans_eq (by ring)

private theorem exists_compactFiniteProfile_degree (ds : List ComplexCharacterData) (v : V n ds) :
    ∃ N, compactFiniteProfile ds v ∈ continuousDegree n N := by
  let P := compactFiniteProfile (n := n) ds
  let ρ := complexStandardRep n ds
  let J := (ContinuousMap.coeFnLinearMap ℂ).comp P
  have hGK := isComplexGKModule_complexStandardModule n ds
  let S := FiniteVectors.orbitSpan ρ v
  let : FiniteDimensional ℂ S := hGK.1 v
  have hSpan : translateSpan (P v) ≤ S.map J := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨ρ k v, FiniteVectors.action_mem_orbitSpan ρ k v, funext fun x => compactFiniteProfile_rep ds v k x⟩
  let : FiniteDimensional ℂ (translateSpan (P v)) := Submodule.finiteDimensional_of_le hSpan
  obtain ⟨N, hN⟩ := exists_mem_degreeLE (mem_polynomialFunctions_of_finiteDimensional (P v).continuous)
  exact ⟨N, mem_continuousDegree.mpr hN⟩

/-- The compact-finite standard module included in the smooth carrier of its compact Banach model. -/
def compactSmoothInclusion (ds : List ComplexCharacterData) : V n ds →ₗ[ℂ] D n (R₀ n ds) :=
  (smoothKFinite ℂ n (R₀ n ds)).subtype.comp (ComplexStandardCompactBanach.compactFiniteEquiv ds).toLinearMap

theorem derivativeCLM_standardWord {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ds : List ComplexCharacterData} (R : G n →* (E →L[ℂ] E)) (f : V n ds →ₗ[ℂ] D n R)
    (hf : IsSmoothGKIntertwiner ℂ n R (complexStandardRep n ds) (complexStandardLie n ds) f)
    (Xs Ys : List (M n)) (v : V n ds) :
    derivativeCLM (matrixModel ℂ n) R Ys (f (Xs.foldr (fun X w => standardDirection ds X w) v)) =
      derivativeCLM (matrixModel ℂ n) R (Ys ++ Xs) (f v) := by
  induction Xs generalizing Ys with
  | nil => simp only [List.foldr_nil, List.append_nil]
  | cons X Xs ih =>
    let I := matrixModel ℂ n
    change derivativeCLM I R Ys (f (complexStandardLie n ds (1 ⊗ₜ[ℝ] X)
      (Xs.foldr (fun X w => standardDirection ds X w) v))) = _
    rw [hf.2]
    change derivativeCoordinates I R
      (operator I R X (f (Xs.foldr (fun X w => standardDirection ds X w) v))) Ys = _
    rw [derivativeCoordinates_operator]
    exact (ih (Ys ++ [X])).trans (by rw [List.append_assoc, List.singleton_append])

/-- Intertwiner values on compact-finite complex standard vectors are bounded by
finitely many derivative seminorms of the compact Banach standard model. -/
def ComplexPrincipalSeriesWordBoundStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (ds : List ComplexCharacterData)
    (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : G n →* (E →L[ℂ] E)) (f : V n ds →ₗ[ℂ] D n R),
    IsContinuousRepresentation R →
    IsSmoothGKIntertwiner ℂ n R (complexStandardRep n ds) (complexStandardLie n ds) f →
    ∃ (S : Finset (List (M n))) (C : ℝ), 0 ≤ C ∧
      ∀ v : V n ds, ‖derivativeCLM (matrixModel ℂ n) R [] (f v)‖ ≤
        C * ∑ Xs ∈ S, ‖derivativeCLM (matrixModel ℂ n) (R₀ n ds) Xs (compactSmoothInclusion ds v)‖

set_option maxHeartbeats 800000 in
theorem complexPrincipalSeriesWordBound : ComplexPrincipalSeriesWordBoundStatement.{uE} := by
  intro n hn ds E _ _ _ R f hR hf
  classical
  let V₀ := V n ds
  let P := compactFiniteProfile (n := n) ds
  let : NormedAddCommGroup V₀ := NormedAddCommGroup.induced V₀ C(U n, ℂ) P (injective_compactFiniteProfile ds)
  let : NormedSpace ℂ V₀ := NormedSpace.induced ℂ V₀ C(U n, ℂ) P
  let I := matrixModel ℂ n
  let T : V₀ →ₗ[ℂ] E := (derivativeCLM I R []).toLinearMap.comp f
  let W (N : ℕ) : Submodule ℂ V₀ := (continuousDegree n N).comap P
  obtain ⟨C, d, hC, hDegree⟩ := complexPrincipalSeriesDegreeBound n ds E R f hR hf
  obtain ⟨Γ, B, hB, hApprox⟩ := standardProfileApproximation n hn
  have hMono : Monotone W := fun i j hij v hv =>
    mem_continuousDegree.mpr (degreeLE_mono hij (mem_continuousDegree.mp hv))
  obtain ⟨S, F, hF, hBound⟩ := polynomialFiltrationWordBound V₀ E W T (M n) Γ
    (standardDirection ds) C B d hC hB hMono (exists_compactFiniteProfile_degree ds) hDegree (hApprox ds)
  let e := compactSmoothInclusion (n := n) ds
  have he : IsSmoothGKIntertwiner ℂ n (R₀ n ds) (complexStandardRep n ds) (complexStandardLie n ds) e :=
    ComplexStandardCompactBanach.isSmoothGKIntertwiner_compactFiniteEquiv ds
  have hEmpty (v : V₀) : ‖derivativeCLM I (R₀ n ds) [] (e v)‖ = ‖v‖ := by
    rw [derivativeCLM_apply, iteratedLieDerivative_nil]
    change ‖(toSmooth I (R₀ n ds) (ComplexStandardCompactBanach.derivativeEquiv ds ((ComplexWhittakerSmoothExtension.finiteToSmooth (ds := ds)) v))).val‖ = _
    rw [ComplexStandardCompactBanach.toSmooth_derivativeEquiv]
    rfl
  have hWord (Xs : List (M n)) (v : V₀) :
      ‖applyWord (standardDirection ds) Xs v‖ = ‖derivativeCLM I (R₀ n ds) Xs (e v)‖ := by
    change ‖Xs.foldr (fun X w => standardDirection ds X w) v‖ = _
    rw [← hEmpty, derivativeCLM_standardWord (R₀ n ds) e he]
    rfl
  refine ⟨S, F, hF, fun v => ?_⟩
  change ‖T v‖ ≤ F * ∑ Xs ∈ S, ‖derivativeCLM I (R₀ n ds) Xs (e v)‖
  simpa only [hWord] using hBound v

end Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac
