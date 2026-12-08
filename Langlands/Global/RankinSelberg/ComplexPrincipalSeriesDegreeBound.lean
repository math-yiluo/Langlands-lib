import Langlands.Global.RankinSelberg.ComplexCompactConvolutionEstimate
import Langlands.Global.RankinSelberg.ComplexStandardCompactOrbitSynthesis

/-! # A degree bound for complex standard-module intertwiners -/

noncomputable section

open scoped Matrix.Norms.Operator
open scoped Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open DerivativeSmoothVectors UnitaryFinitePolynomial

universe uE

local notation "G" n:max => Langlands.GeneralLinear n ℂ
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "M" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "V" n:max ds:max => Automorphic.complexStandardKFinite n ds
local notation "D" n:max R:max => DerivativeSmoothVectors (matrixModel ℂ n) R
local notation:max "ε" n:max R:max => derivativeCLM (matrixModel ℂ n) R []

/-- Every smooth intertwiner on the compact-finite complex standard module
is bounded by the profile supremum norm times a polynomial in the degree. -/
def ComplexPrincipalSeriesDegreeBoundStatement : Prop :=
  ∀ (n : ℕ) (ds : List ComplexCharacterData)
    (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : G n →* (E →L[ℂ] E)) (f : V n ds →ₗ[ℂ] D n R),
    IsContinuousRepresentation R →
    IsSmoothGKIntertwiner ℂ n R (complexStandardRep n ds) (complexStandardLie n ds) f →
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
      ∀ (N : ℕ) (v : V n ds), compactFiniteProfile ds v ∈ continuousDegree n N →
        ‖ε n R (f v)‖ ≤ C * (1 + (N : ℝ)) ^ d * ‖compactFiniteProfile ds v‖

set_option maxHeartbeats 800000 in
theorem complexPrincipalSeriesDegreeBound : ComplexPrincipalSeriesDegreeBoundStatement.{uE} := by
  intro n ds E _ _ _ R f hR hf
  classical
  let μ := Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n
  let P := compactFiniteProfile (n := n) ds
  obtain ⟨ξ₀, hξ, A, e, b, hA, hconv⟩ := complexCompactConvolutionEstimate n ds
  let ξ : V n ds := ⟨ξ₀.val, ξ₀.property, hξ⟩
  have hξ₀ : (ComplexWhittakerSmoothExtension.finiteToSmooth (ds := ds)) ξ = ξ₀ := Subtype.ext rfl
  obtain ⟨C, d, hC, hS⟩ := complexStandardCompactOrbitSynthesis n ds E R f hR hf
  let B := 2 * A + 1
  let q := e * d + e
  let F := ‖ε n R (f ξ)‖
  have hB : 1 ≤ B := by dsimp [B]; linarith
  refine ⟨2 * C * A ^ d * A * F * B ^ q, 2 * q, by positivity, fun N v hv => ?_⟩
  let p := 1 + (N : ℝ)
  let t := B * p ^ 2
  have hp : 1 ≤ p := le_add_of_nonneg_right (Nat.cast_nonneg N)
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hp)
  have hsmall : A * t⁻¹ * p ^ 2 ≤ 1 / 2 := by
    have hB' : 0 < B := zero_lt_one.trans_le hB
    calc
      _ = A / B := by dsimp [t]; field_simp [hB'.ne', hp'.ne']
      _ ≤ _ := (div_le_iff₀ hB').mpr (by dsimp [B]; linarith)
  obtain ⟨hg, hb, htest⟩ := hconv t ht
  let g := scaleElement n t
  let κ := translatedProfile ds (b t) g ξ₀
  let L := leftConvolution μ κ
  let Q := LinearMap.range P ⊓ continuousDegree n N
  let inclusion : Q →ₗ[ℂ] continuousDegree n N := Submodule.inclusion inf_le_right
  let : FiniteDimensional ℂ Q := FiniteDimensional.of_injective inclusion (Submodule.inclusion_injective _)
  have hL {u : C(U n, ℂ)} (hu : u ∈ Q) : L u ∈ Q := by
    obtain ⟨w, rfl⟩ := hu.1
    obtain ⟨z, hz, -⟩ := hS (b t) g ξ w
    rw [hξ₀] at hz
    exact ⟨⟨z, hz⟩, leftConvolution_mem_inputDegree μ κ hu.2⟩
  let J : Q →ₗ[ℂ] Q := L.toLinearMap.restrict fun _ hu => hL hu
  have herr (u : Q) : ‖J u - u‖ ≤ (1 / 2 : ℝ) * ‖u‖ := by
    obtain ⟨w, hw⟩ := u.property.1
    have hphase : IsPhaseCovariant ds u.val :=
      hw ▸ compactRestriction_phaseCovariant ds ((ComplexWhittakerSmoothExtension.finiteToSmooth (ds := ds)) w)
    change ‖L u.val - u.val‖ ≤ _
    exact (htest N u.val u.property.2 hphase).trans
      (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  have hinverse (u : Q) : ‖u‖ ≤ 2 * ‖J u‖ := by
    have htri : ‖u‖ ≤ ‖J u‖ + ‖J u - u‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (J u) (J u - u)
    linarith [herr u]
  have hJzero (u : Q) (hu : J u = 0) : u = 0 := by
    have hu' := hinverse u
    rw [hu, norm_zero, mul_zero, norm_le_zero_iff] at hu'
    exact hu'
  have hJ : Function.Surjective J := LinearMap.injective_iff_surjective.mp (by
    intro u w huw
    apply sub_eq_zero.mp
    exact hJzero (u - w) (by rw [map_sub, huw, sub_self]))
  let y : Q := ⟨P v, ⟨⟨v, rfl⟩, hv⟩⟩
  obtain ⟨u, hu⟩ := hJ y
  obtain ⟨w, hw⟩ := u.property.1
  obtain ⟨z, hz, hzf⟩ := hS (b t) g ξ w
  rw [hξ₀] at hz
  have hzv : z = v := injective_compactFiniteProfile ds (by
    have hu' := congrArg Subtype.val hu
    change L u.val = P v at hu'
    change P z = L (P w) at hz
    rw [hz, hw, hu'])
  have hwn : ‖P w‖ ≤ 2 * ‖P v‖ := by
    have h := hinverse u
    rw [hu] at h
    exact hw ▸ h
  rw [hzv] at hzf
  have hg₀ : 0 ≤ Langlands.Archimedean.unitHeight (A := M n) g := zero_le_one.trans (Langlands.Archimedean.one_le_unitHeight g)
  calc
    _ ≤ C * Langlands.Archimedean.unitHeight (A := M n) g ^ d * (‖b t‖ * F) * ‖P w‖ := hzf
    _ ≤ C * (A * t ^ e) ^ d * ((A * t ^ e) * F) * (2 * ‖P v‖) := by gcongr
    _ = 2 * C * A ^ d * A * F * t ^ q * ‖P v‖ := by
      dsimp only [q]
      rw [mul_pow A, ← pow_mul t, pow_add t]
      ring
    _ = (2 * C * A ^ d * A * F * B ^ q) * p ^ (2 * q) * ‖P v‖ := by
      dsimp only [t]
      rw [mul_pow B, ← pow_mul p]
      ring

end Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac
