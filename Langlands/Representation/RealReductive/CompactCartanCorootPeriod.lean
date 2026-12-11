import Langlands.Representation.RealReductive.CompactCartanCorootEvaluation
import Langlands.Representation.RealReductive.NoncompactCartanCorootCocharacter

/-! # The real coroot direction and analytic integrality -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

open private exists_isSl2Triple_ellipticCartan from
  Langlands.Representation.RealReductive.EllipticCartanRootAlgebra
open private includeRight_injective from
  Langlands.Representation.RealReductive.InnerTypeConnectedProof

/-- The real compact Cartan vector obtained from the normalized complex
coroot by multiplication by `i`. -/
def compactCartanCorootGenerator (α : 𝔱 →ₗ[ℝ] ℂ) : 𝔱 :=
  (2 / R.rootPairing 𝔱 α α) • R.corootVector 𝔱 α

theorem compactCartanCorootEvaluation_eq_im_generator (α ν : 𝔱 →ₗ[ℝ] ℂ) :
    R.compactCartanCorootEvaluation α ν = (ν (R.compactCartanCorootGenerator α)).im := by
  rw [R.compactCartanCorootEvaluation_apply, compactCartanCorootGenerator, map_smul]
  simp [rootPairing, Complex.real_smul, Complex.mul_im]

/-- The real coroot direction of a compact Cartan exponentiates with period `2π`. -/
theorem compactCartanCorootGenerator_exp_period (hI : R.IsInnerType)
    (h𝔱 : R.IsCompactCartan 𝔱) {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsRoot 𝔱 α) :
    R.exp (((2 * Real.pi) • R.compactCartanCorootGenerator α : 𝔱) : R.lieAlgebra) = 1 := by
  let H := R.corootVector 𝔱 α
  let r := (α H).im
  have hr : r ≠ 0 := (R.rootPairing_self_pos_of_isEllipticCartan hI h𝔱.isEllipticCartan hα).ne'
  have hαH : α H = (r : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.mul_re, (compactCartanRootNegation R 𝔱 h𝔱 α hα).1 H]
    · simp [r, Complex.mul_im]
  obtain ⟨E, _, F, _, ht⟩ := exists_isSl2Triple_ellipticCartan R hI h𝔱.isEllipticCartan hα
  have hper := R.complexExp_sl2_period_of_cartan h𝔱.1 H ht
    (rfl : R.normalizedCartanCoroot α = (2 / α H) • ((1 : ℂ) ⊗ₜ[ℝ] (H : R.lieAlgebra)))
  have hcoef : (2 * Real.pi * Complex.I : ℂ) * (2 / α H) =
      (((2 * Real.pi) * (2 / r) : ℝ) : ℂ) := by
    rw [hαH]
    push_cast
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    field_simp [hr', Complex.I_ne_zero]
  let V : 𝔱 := (2 * Real.pi) • R.compactCartanCorootGenerator α
  have hv : (2 * Real.pi * Complex.I : ℂ) • R.normalizedCartanCoroot α =
      (1 : ℂ) ⊗ₜ[ℝ] (V : R.lieAlgebra) := by
    rw [normalizedCartanCoroot, smul_smul, hcoef, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change (↑((2 * Real.pi) * (2 / r)) : ℂ) ⊗ₜ[ℝ] (H : R.lieAlgebra) =
      (1 : ℂ) ⊗ₜ[ℝ] ((2 * Real.pi) • ((2 / r) • (H : R.lieAlgebra)))
    rw [smul_smul, ← TensorProduct.smul_tmul]
    simp [Complex.real_smul]
  rw [hv, R.complexExp_one_tmul] at hper
  apply R.toUnits_injective
  apply Units.ext
  apply includeRight_injective
  rw [map_one, Units.val_one, map_one]
  exact congrArg Units.val hper

/-- The evaluation of an analytically integral form on the normalized
coroot of a compact Cartan is integral. -/
theorem exists_int_compactCartanCorootEvaluation_of_isAnalyticallyIntegral
    (hI : R.IsInnerType) (h𝔱 : R.IsCompactCartan 𝔱) {α ν : 𝔱 →ₗ[ℝ] ℂ}
    (hα : R.IsRoot 𝔱 α) (hν : R.IsAnalyticallyIntegral 𝔱 ν) :
    ∃ k : ℤ, R.compactCartanCorootEvaluation α ν = (k : ℝ) := by
  let H := R.compactCartanCorootGenerator α
  obtain ⟨ξ, _, hd⟩ := hν
  have hex : Complex.exp (ν ((2 * Real.pi) • H)) = 1 := by
    simpa only [map_one, Units.val_one] using
      (hd ((2 * Real.pi) • H) 1 (R.compactCartanCorootGenerator_exp_period hI h𝔱 hα).symm).symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hex
  have he : (2 * Real.pi) * (ν H).im = (2 * Real.pi) * (k : ℝ) := by
    simpa [map_smul, Complex.real_smul, Complex.mul_im, Complex.mul_re,
      mul_comm, mul_left_comm] using congrArg Complex.im hk
  exact ⟨k, (R.compactCartanCorootEvaluation_eq_im_generator α ν).trans
    (mul_left_cancel₀ (by positivity) he)⟩

end Langlands.RealReductive.RealReductiveGroup
