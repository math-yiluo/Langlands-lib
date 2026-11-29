import Langlands.Analysis.ProbabilityInvariantInversion
import Langlands.Representation.Archimedean.CompactFiniteAverage
import Langlands.Representation.Archimedean.OrthogonalNormalizedPeaks
import Langlands.Representation.Archimedean.RealCompactOrbitLipschitz
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction
import Langlands.Representation.Archimedean.RealStandardCompactOrbitSynthesis
import Langlands.Representation.Archimedean.SmoothCasselmanWallachBound

/-! # Polynomial compact averaging with an arbitrary Banach norm -/

noncomputable section

open Langlands.GeneralLinear Langlands.LocalFactor.Archimedean MeasureTheory
open scoped TensorProduct Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open DerivativeSmoothVectors OrthogonalFinitePolynomial RealPrincipalSeriesHilbert SmoothCasselmanWallachBound

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] OrthogonalFinitePolynomial.secondCountableTopology_orthogonal

universe uV uE

local notation "G" n:max => Langlands.GeneralLinear n ℝ
local notation "K" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "I" n:max => matrixModel ℝ n
local notation "M" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "KF" n:max ds:max => kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)
local notation "D" n:max R:max => DerivativeSmoothVectors (I n) R
local notation:max "ε" n:max R:max => derivativeCLM (I n) R []

/-- Central compact polynomial averages have polynomial image degree, preserve each degree
layer of the compact profile, and approximate the identity in the original Banach norm. -/
def RealBanachProfileApproximationStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (K n) V) (π : (ℂ ⊗[ℝ] M n) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : G n →* (E →L[ℂ] E)) (a : V →ₗ[ℂ] D n R) (ds : List RealBlock) (B : V →ₗ[ℂ] KF n ds),
    IsRealGKModule n ρ π → IsContinuousRepresentation R → IsSmoothGKIntertwiner ℝ n R ρ π a →
    IsRealStandardEmbedding n ρ π ds B →
    ∃ (Γ : Finset (M n)) (C : ℝ), 0 ≤ C ∧ ∀ (t : ℕ), 0 < t →
      ∃ A : Module.End ℂ V,
        (∀ v, compactFiniteProfile ds (B (A v)) ∈ continuousDegree n (t ^ 4)) ∧
        (∀ N v, compactFiniteProfile ds (B v) ∈ continuousDegree n N →
          compactFiniteProfile ds (B (A v)) ∈ continuousDegree n N) ∧
        (∀ X ∈ Γ, ∀ v, A (π (1 ⊗ₜ[ℝ] X) v) = π (1 ⊗ₜ[ℝ] X) (A v)) ∧
        ∀ v, ‖(ε n R) (a (A v - v))‖ ≤ C / (t : ℝ) *
          (‖(ε n R) (a v)‖ + ∑ X ∈ Γ, ‖(ε n R) (a (π (1 ⊗ₜ[ℝ] X) v))‖)

set_option maxHeartbeats 1100000 in
theorem realBanachProfileApproximation : RealBanachProfileApproximationStatement.{uV, uE} := by
  intro n hn V _ _ ρ π E _ _ _ R a ds B hgk hR ha hB
  classical
  let μ := haarOrthogonal n
  let : μ.IsInvInvariant := Langlands.Analysis.probabilityInvariantInversion (K n) μ
  obtain ⟨B₀, hB₀, hPeak⟩ := orthogonalNormalizedPeaks n μ hn
  obtain ⟨L, hL, hLip⟩ := realCompactOrbitLipschitz n E R hR
  let Y := realCompactSkewDirection n
  let Γ := (Finset.univ : Finset (Fin n × Fin n)).image Y
  let b := max 1 (Fintype.card (Fin n × Fin n) : ℝ)
  have hb : 0 ≤ b := zero_le_one.trans (le_max_left _ _)
  refine ⟨Γ, B₀ * (L * b), by positivity, fun t ht => ?_⟩
  obtain ⟨w, hW, hRight, hError⟩ := hPeak t ht
  obtain ⟨A, hA⟩ := CompactFiniteAverage.compactFiniteAverage (K n) μ V ρ hgk.1 hgk.2.1 w.val
  let coeff (v : V) (ℓ : Module.Dual ℂ V) : C(K n, ℂ) := ⟨fun k => ℓ (ρ k v), hgk.2.1 v ℓ⟩
  have hCoeff (v : V) (ℓ : Module.Dual ℂ V) : coeff (A v) ℓ = leftConvolution μ w.val (coeff v ℓ) := by
    ext x
    rw [hRight]
    change (ℓ.comp (ρ x)) (A v) = _
    rw [hA]
    simp only [coeff, ContinuousMap.coe_mk, LinearMap.comp_apply, map_mul, Module.End.mul_apply]
  have hK (k : K n) (v : V) : A (ρ k v) = ρ k (A v) := by
    apply Module.eval_apply_injective ℂ
    apply LinearMap.ext
    intro ℓ
    have h₁ (u : V) : coeff u ℓ 1 = ℓ u := by simp [coeff]
    have hShift : coeff (ρ k v) ℓ = ⟨fun x => coeff v ℓ (x * k),
        (coeff v ℓ).continuous.comp (continuous_id.mul continuous_const)⟩ := by
      ext x
      change ℓ (ρ x (ρ k v)) = ℓ (ρ (x * k) v)
      rw [map_mul, Module.End.mul_apply]
    change ℓ (A (ρ k v)) = coeff (A v) ℓ k
    rw [← h₁, hCoeff, hCoeff, hShift, leftConvolution_rightTranslate, one_mul]
  have hLie (X : M n) (hX : Xᵀ = -X) (v : V) :
      A (π (1 ⊗ₜ[ℝ] X) v) = π (1 ⊗ₜ[ℝ] X) (A v) := by
    apply Module.eval_apply_injective ℂ
    apply LinearMap.ext
    intro ℓ
    let γ := InductionStages.expCurve X hX
    have hDer := hgk.2.2.1 γ X (InductionStages.expCurve_zero X hX) (InductionStages.hasDerivAt_expCurve X hX)
    exact (hDer v (ℓ.comp A)).unique (by
      change HasDerivAt (fun s => ℓ (A (ρ (γ s) v))) _ 0
      simp_rw [hK]
      exact hDer (A v) ℓ)
  let F := (compactFiniteProfile ds).comp B
  let ℓ₀ : Module.Dual ℂ V := (ContinuousMap.evalCLM ℂ (1 : K n)).toLinearMap.comp F
  have hProf (v : V) : F v = coeff v ℓ₀ := by
    ext k
    have he := hB.1 (orthogonalCompactEquiv n k) v
    change (B (ρ k v)).val = Whittaker.rightTranslation ℂ (G n) (Unitary.toUnits k) (B v).val at he
    change (B v).val (Unitary.toUnits k) = (B (ρ k v)).val (Unitary.toUnits (1 : K n))
    rw [he]
    change _ = (B v).val (Unitary.toUnits (1 : K n) * Unitary.toUnits k)
    rw [map_one, one_mul]
  have hConv (v : V) : F (A v) = leftConvolution μ w.val (F v) := by
    rw [hProf, hProf, hCoeff]
  refine ⟨A, fun v => ?_, fun N v hv => ?_, ?_, fun v => ?_⟩
  · change F (A v) ∈ _
    rw [hConv]
    exact leftConvolution_mem_kernelDegree μ hW (F v)
  · change F (A v) ∈ _
    rw [hConv]
    exact leftConvolution_mem_inputDegree μ w.val hv
  · intro X hX v
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
    exact hLie (Y i) (realCompactSkewDirection_transpose n i) v
  · let e₀ : V →ₗ[ℂ] E := (ε n R).toLinearMap.comp a
    obtain ⟨Λ, hΛ, hΛv⟩ := exists_dual_vector'' ℂ (e₀ (A v - v))
    let ℓ := Λ.toLinearMap.comp e₀
    let u := coeff v ℓ
    have hU (k : K n) : u k = Λ (R (Unitary.toUnits k) (e₀ v)) := by
      change Λ ((ε n R) (a (ρ k v))) = _
      rw [ha.1]
      rfl
    have hEq : ‖(leftConvolution μ w.val u - u) 1‖ = ‖e₀ (A v - v)‖ := by
      rw [ContinuousMap.sub_apply, show leftConvolution μ w.val u = coeff (A v) ℓ from (hCoeff v ℓ).symm]
      change ‖Λ (e₀ (ρ 1 (A v))) - Λ (e₀ (ρ 1 v))‖ = _
      simp only [map_one, Module.End.one_apply, ← map_sub, hΛv, norm_algebraMap', norm_norm]
    have hWord (X : M n) : derivativeCLM (I n) R [X] (a v) = e₀ (π (1 ⊗ₜ[ℝ] X) v) := by
      change _ = (ε n R) (a (π (1 ⊗ₜ[ℝ] X) v))
      rw [ha.2]
      exact (derivativeCLM_nil_operatorWord R [X] (a v)).symm
    let p := ‖e₀ v‖ + ∑ X ∈ Γ, ‖e₀ (π (1 ⊗ₜ[ℝ] X) v)‖
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have hSum : (∑ i : Fin n × Fin n, ‖e₀ (π (1 ⊗ₜ[ℝ] Y i) v)‖) ≤
        b * (∑ X ∈ Γ, ‖e₀ (π (1 ⊗ₜ[ℝ] X) v)‖) := calc
      _ ≤ ∑ _i : Fin n × Fin n, ∑ X ∈ Γ, ‖e₀ (π (1 ⊗ₜ[ℝ] X) v)‖ := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact Finset.single_le_sum (f := fun X => ‖e₀ (π (1 ⊗ₜ[ℝ] X) v)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_image_of_mem Y hi)
      _ = (Fintype.card (Fin n × Fin n) : ℝ) * (∑ X ∈ Γ, ‖e₀ (π (1 ⊗ₜ[ℝ] X) v)‖) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hScale : ‖e₀ v‖ + ∑ i : Fin n × Fin n, ‖e₀ (π (1 ⊗ₜ[ℝ] Y i) v)‖ ≤ b * p := by
      dsimp only [p]
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)) hSum
    have hLip' (x y : K n) : ‖u y - u x‖ ≤ (L * b * p) * ‖(y : M n) - (x : M n)‖ := by
      have h := hLip (a v) x y
      simp_rw [hWord] at h
      rw [hU, hU, ← map_sub]
      refine ((Λ.le_of_opNorm_le hΛ _).trans_eq (one_mul _)).trans (h.trans ?_)
      rw [mul_assoc L b p]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale hL) (norm_nonneg _)
    change ‖e₀ (A v - v)‖ ≤ (B₀ * (L * b)) / (t : ℝ) * p
    rw [← hEq]
    calc
      _ ≤ ‖leftConvolution μ w.val u - u‖ := ContinuousMap.norm_coe_le_norm _ _
      _ ≤ B₀ / (t : ℝ) * (L * b * p) := hError u (L * b * p) (by positivity) hLip'
      _ = _ := by ring

end Langlands.Archimedean
