import Langlands.Shimura.PEL.HarrisRegularEllipticSliceCentralizer
import Langlands.Shimura.Unitary.HarrisRealMultiplierPositive
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-! # The real spectral criterion for compact slice centralizers -/

noncomputable section

open Algebra NumberField
open scoped Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem norm_eq_one_of_mem_spectrum_compact_subgroup {H R : Type*} [Group H]
    [TopologicalSpace H] [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (K : Subgroup H) (hK : IsCompact (K : Set H)) (f : H →* R)
    (hf : Continuous f) {x : H} (hx : x ∈ K) {z : ℂ} (hz : z ∈ spectrum ℂ (f x)) :
    ‖z‖ = 1 := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hle {y : H} (hy : y ∈ K) {w : ℂ} (hw : w ∈ spectrum ℂ (f y)) : ‖w‖ ≤ 1 := by
    by_contra! h
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B * ‖(1 : R)‖) h
    have hb := spectrum.norm_le_norm_mul_of_mem (spectrum.pow_mem_pow (f y) k hw)
    rw [norm_pow, ← map_pow] at hb
    exact (not_lt_of_ge (hb.trans (mul_le_mul_of_nonneg_right (hB _ (K.pow_mem hy k))
      (norm_nonneg _)))) hk
  have hz0 : z ≠ 0 := fun h => spectrum.zero_notMem ℂ (f.toHomUnits x).isUnit (h ▸ hz)
  have hzinv : z⁻¹ ∈ spectrum ℂ (f x⁻¹) := by
    have h := spectrum.inv₀_mem_inv (a := f.toHomUnits x) hz
    rwa [← map_inv, MonoidHom.coe_toHomUnits] at h
  have hinv := hle (K.inv_mem hx) hzinv
  rw [_root_.norm_inv, inv_le_one₀ (norm_pos_iff.mpr hz0)] at hinv
  exact le_antisymm (hle hx hz) hinv

/-- At the Harris signatures with positive multipliers, the spectral condition
on a regular real point is equivalent to compactness of its slice centralizer. -/
abbrev RegularRealSliceCompactnessStatement : Prop :=
  (3 ≤ n ∨ ∃ u, u ≠ C.distinguished) →
  ∀ γ : G, IsRegularSemisimple D C γ →
    (IsCompact (sliceCentralizer D γ : Set G₁) ↔ IsElliptic D C γ)

theorem regularRealSliceCompactness : RegularRealSliceCompactnessStatement D C := by
  intro hr γ hγ
  refine ⟨?_, isCompact_sliceCentralizer_of_isRegularElliptic D C hγ⟩
  intro hk τ z hz
  let f : G₁ →* Mat :=
    { toFun := fun g => pointMatrices D C g.val τ
      map_one' := congrFun (pointMatrices_one D C) τ
      map_mul' := fun g h => pointMatrices_mul_apply D C g.val h.val τ }
  have hf : Continuous f :=
    ((continuous_apply τ).comp (continuous_pointMatrices D C)).comp continuous_subtype_val
  have hg : normalized σ γ ∈ sliceCentralizer D γ := by
    change (normalized σ γ)⁻¹ * normalized σ γ * normalized σ γ = normalized σ γ
    rw [inv_mul_cancel, one_mul]
  let r : ℂˣ := Units.map Complex.ofRealHom.toMonoidHom (scale σ γ)
  have hnorm : f (normalized σ γ) = r⁻¹ • pointMatrices D C γ τ := by
    change pointMatrices D C (normalized σ γ).val τ = _
    rw [pointMatrices_normalized, Units.smul_def, Units.val_inv_eq_inv_val,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_inv (K := ℂ)]
    rfl
  have hz' : z ∈ spectrum ℂ (pointMatrices D C γ τ) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hz
  have hspec : (r⁻¹ • z) ∈ spectrum ℂ (f (normalized σ γ)) := by
    rw [hnorm, spectrum.unit_smul_eq_smul]
    exact Set.mem_smul_set.mpr ⟨z, hz', rfl⟩
  have hunit := norm_eq_one_of_mem_spectrum_compact_subgroup
    (sliceCentralizer D γ) hk f hf hg hspec
  have hsq : Complex.normSq (r⁻¹ • z) = 1 := by
    rw [← Complex.sq_norm, hunit, one_pow]
  have hs : (scale σ γ : ℝ) ^ 2 = (multiplier σ γ : ℝ) := by
    have hp : 0 < (multiplier σ γ : ℝ) := D.realMultiplier_positive C hr γ
    change (Real.sqrt |(multiplier σ γ : ℝ)|) ^ 2 = _
    rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos hp]
  change Complex.normSq (((r⁻¹ : ℂˣ) : ℂ) * z) = 1 at hsq
  rw [Complex.normSq_mul, Units.val_inv_eq_inv_val, Complex.normSq_inv] at hsq
  change (Complex.normSq ((scale σ γ : ℝ) : ℂ))⁻¹ * Complex.normSq z = 1 at hsq
  rw [Complex.normSq_ofReal, ← pow_two, hs] at hsq
  simpa only [mul_one] using (inv_mul_eq_iff_eq_mul₀ (multiplier σ γ).ne_zero).mp hsq

end Langlands.Shimura.KottwitzReal
