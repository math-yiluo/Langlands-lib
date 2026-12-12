import Langlands.Representation.RealReductive.CompactCartanRootCharacterDifferential
import Langlands.Representation.RealReductive.ExponentialOneParameterLaw
import Langlands.Representation.RealReductive.NoncompactCartanCorootCocharacter
import Langlands.Representation.RealReductive.ParabolicCompactLevi
import Langlands.Representation.RealReductive.ProductExpChart
import Langlands.Representation.RealReductive.RealCartanRootCayley

/-! # The real root reflection representative and the coroot sign -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)

/-- The real root reflection representative `exp (π/2 (E - F))`. -/
def reflectionRepresentative : G :=
  R.exp ((Real.pi / 2) • P.compactDirection)

theorem reflectionRepresentative_mem_maximalCompact :
    P.reflectionRepresentative ∈ R.maximalCompact := by
  apply R.exp_mem_maximalCompact
  apply R.realKAlgebra.smul_mem
  exact R.mem_realKAlgebra.mpr (congrArg Subtype.val P.daggerLie_compactDirection)

private theorem compactDirection_lie (X : h) :
    ⁅P.compactDirection, (X : R.lieAlgebra)⁆ =
      -(α X).re • (P.positive + R.daggerLie P.positive) := by
  rw [← lie_skew, compactDirection, lie_sub, P.positive_bracket, P.negative_bracket]
  module

private theorem compactDirection_lie_sum :
    ⁅P.compactDirection, P.positive + R.daggerLie P.positive⁆ =
      (2 : ℝ) • (P.coroot : R.lieAlgebra) := by
  rw [compactDirection, sub_lie, lie_add, lie_add, lie_self, lie_self,
    ← lie_skew (R.daggerLie P.positive), P.bracket]
  module

private theorem adjoint_reflectionRepresentative_coroot :
    R.adjoint P.reflectionRepresentative (P.coroot : R.lieAlgebra) = -(P.coroot : R.lieAlgebra) := by
  let Z := (Real.pi / 2) • P.compactDirection
  let H : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (P.coroot : R.lieAlgebra)
  let S : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (P.positive + R.daggerLie P.positive)
  have hH : ⁅(1 : ℂ) ⊗ₜ[ℝ] Z, H⁆ = -(Real.pi : ℂ) • S := by
    dsimp only [Z, H, S]
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, smul_lie, P.compactDirection_lie,
      P.coroot_value, smul_smul, show Real.pi / 2 * -2 = -Real.pi by ring,
      ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Complex.real_smul,
      Complex.ofReal_neg, smul_eq_mul, mul_one]
  have hS : ⁅(1 : ℂ) ⊗ₜ[ℝ] Z, S⁆ = (Real.pi : ℂ) • H := by
    dsimp only [Z, H, S]
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, smul_lie, P.compactDirection_lie_sum,
      smul_smul, div_mul_cancel₀ _ (by norm_num), ← TensorProduct.smul_tmul,
      TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul, mul_one]
  have hY : ⁅(1 : ℂ) ⊗ₜ[ℝ] Z, H + Complex.I • S⁆ =
      ((Real.pi : ℂ) * Complex.I) • (H + Complex.I • S) := by
    rw [lie_add ((1 : ℂ) ⊗ₜ[ℝ] Z), lie_smul, hH, hS, smul_add, smul_smul, smul_smul,
      mul_assoc, Complex.I_mul_I, mul_neg_one, mul_comm Complex.I, add_comm]
  have he := R.complexAdjoint_exp_apply_of_lie_eq_smul hY
  rw [Complex.exp_pi_mul_I, neg_one_smul] at he
  have hr := congrArg (R.complexLieAlgebraCoefficient Complex.reLm) he
  simpa only [reflectionRepresentative, Z, H, S, map_add, map_smul, map_neg, R.complexAdjoint_tmul,
    R.complexLieAlgebraCoefficient_tmul, Complex.reLm_coe, Complex.one_re, one_smul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, Complex.I_re, zero_smul, add_zero] using hr

/-- The group representative acts on the real Cartan by the normalized coroot reflection. -/
theorem adjoint_reflectionRepresentative (X : h) :
    R.adjoint P.reflectionRepresentative (X : R.lieAlgebra) =
      (X : R.lieAlgebra) - (α X).re • (P.coroot : R.lieAlgebra) := by
  let a := (α X).re / 2
  let Y : h := X - a • P.coroot
  have hY : (α Y).re = 0 := by
    change (Complex.reLm.comp α) (X - a • P.coroot) = 0
    rw [map_sub, map_smul]
    change (α X).re - a * (α P.coroot).re = 0
    rw [P.coroot_value]
    dsimp only [a]
    ring
  have hLie : ⁅(1 : ℂ) ⊗ₜ[ℝ] ((Real.pi / 2) • P.compactDirection),
      (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)⁆ =
        (0 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, smul_lie, P.compactDirection_lie, hY]
    simp
  have he := R.complexAdjoint_exp_apply_of_lie_eq_smul hLie
  rw [Complex.exp_zero, one_smul, R.complexAdjoint_tmul] at he
  have hfix : R.adjoint P.reflectionRepresentative (Y : R.lieAlgebra) = Y := by
    have hr := congrArg (R.complexLieAlgebraCoefficient Complex.reLm) he
    simpa only [reflectionRepresentative, R.complexLieAlgebraCoefficient_tmul, Complex.reLm_coe, Complex.one_re,
      one_smul] using hr
  have hX : (X : R.lieAlgebra) = (Y : R.lieAlgebra) + a • (P.coroot : R.lieAlgebra) :=
    (sub_add_cancel _ _).symm
  calc
    _ = R.adjoint P.reflectionRepresentative ((Y : R.lieAlgebra) + a • (P.coroot : R.lieAlgebra)) :=
      congrArg (R.adjoint P.reflectionRepresentative) hX
    _ = _ := by
      rw [map_add, map_smul, hfix, P.adjoint_reflectionRepresentative_coroot]
      change (X : R.lieAlgebra) - a • (P.coroot : R.lieAlgebra) + a • (-(P.coroot : R.lieAlgebra)) = _
      dsimp only [a]
      module

/-- The coroot sign is the square of the real reflection representative. -/
def corootSign : G := P.reflectionRepresentative ^ 2

theorem corootSign_eq_exp : P.corootSign = R.exp (Real.pi • P.compactDirection) := by
  unfold corootSign reflectionRepresentative
  rw [pow_two, ← R.exp_add_smul, add_halves]

/-- In the compact Cartan direction of the inverse Cayley transform, the
coroot sign is the value of the cocharacter at `-1`. -/
theorem toUnits_corootSign_eq_noncompactCorootCocharacter_neg_one
    {C : LieSubalgebra ℝ R.lieAlgebra} {β : C →ₗ[ℝ] ℂ} {T : C} {U V : R.lieAlgebra}
    (hC : R.IsCartanSubalgebra C) (hUV : R.IsNoncompactCartanRootPlane β U V)
    (hT : (β T).im = 1) (hbr : ⁅U, V⁆ = (T : R.lieAlgebra))
    (hdir : (T : R.lieAlgebra) = (2 : ℝ)⁻¹ • P.compactDirection) :
    Units.map Algebra.TensorProduct.includeRight.toMonoidHom (R.toUnits P.corootSign) =
      R.noncompactCorootCocharacter hC hUV hT hbr (-1) := by
  rw [P.corootSign_eq_exp, R.noncompactCorootCocharacter_neg_one hC hUV hT hbr, hdir]
  have hc : (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (2 * Real.pi) = (Real.pi : ℂ) := by
    push_cast
    ring
  have ht : (Real.pi : ℂ) ⊗ₜ[ℝ] P.compactDirection =
      (1 : ℂ) ⊗ₜ[ℝ] (Real.pi • P.compactDirection) := by
    rw [← TensorProduct.smul_tmul, Complex.real_smul, mul_one]
  rw [← TensorProduct.smul_tmul, Complex.real_smul, hc, ht, R.complexExp_one_tmul]

private theorem adjoint_daggerLie_of_mem_maximalCompact {z : G}
    (hz : z ∈ R.maximalCompact) (X : R.lieAlgebra) :
    R.adjoint z (R.daggerLie X) = R.daggerLie (R.adjoint z X) := by
  apply Subtype.ext
  simp only [R.coe_adjoint_apply, R.coe_daggerLie]
  simpa only [R.ad_apply] using R.ad_dagger_of_mem_maximalCompact hz (X : A)

/-- A compact element fixing the real root vector commutes with the reflection representative. -/
theorem reflectionRepresentative_conj_eq_of_adjoint_positive_eq {z : G}
    (hz : z ∈ R.maximalCompact) (hE : R.adjoint z P.positive = P.positive) :
    P.reflectionRepresentative * z * P.reflectionRepresentative⁻¹ = z := by
  have hL : R.adjoint z P.compactDirection = P.compactDirection := by
    rw [compactDirection, map_sub, adjoint_daggerLie_of_mem_maximalCompact hz, hE]
  have he := R.exp_adjoint_eq z ((Real.pi / 2) • P.compactDirection)
  rw [map_smul, hL] at he
  change P.reflectionRepresentative = z * P.reflectionRepresentative * z⁻¹ at he
  have hc : P.reflectionRepresentative * z = z * P.reflectionRepresentative := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (· * z) he
  rw [hc, mul_assoc, mul_inv_cancel, mul_one]

/-- A compact element negating the real root vector is moved by the coroot sign
under conjugation by the reflection representative. -/
theorem reflectionRepresentative_conj_eq_corootSign_mul {z : G}
    (hz : z ∈ R.maximalCompact) (hE : R.adjoint z P.positive = -P.positive) :
    P.reflectionRepresentative * z * P.reflectionRepresentative⁻¹ = P.corootSign * z := by
  have hL : R.adjoint z P.compactDirection = -P.compactDirection := by
    rw [compactDirection, map_sub, adjoint_daggerLie_of_mem_maximalCompact hz, hE, map_neg, neg_sub]
    abel
  have he := R.exp_adjoint_eq z ((Real.pi / 2) • P.compactDirection)
  rw [map_smul, hL, smul_neg, R.exp_neg] at he
  change P.reflectionRepresentative⁻¹ = z * P.reflectionRepresentative * z⁻¹ at he
  have hc : z * P.reflectionRepresentative⁻¹ = P.reflectionRepresentative * z := by
    have h := congrArg (· * z) (congrArg Inv.inv he)
    simpa only [inv_inv, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one] using h.symm
  rw [mul_assoc, hc, ← mul_assoc, corootSign, pow_two]

/-- On the sign-changing coset, a character evaluating to `-1` on the coroot
sign has its value negated by conjugation by the real reflection representative. -/
theorem reflectionRepresentative_conj_character_eq_neg
    (Z : Subgroup G) (χ : Z →* ℂˣ) (hγ : P.corootSign ∈ Z)
    (hχ : χ ⟨P.corootSign, hγ⟩ = -1) (z : Z) (hz : (z : G) ∈ R.maximalCompact)
    (hE : R.adjoint (z : G) P.positive = -P.positive) :
    ∃ hz' : P.reflectionRepresentative * (z : G) * P.reflectionRepresentative⁻¹ ∈ Z,
      χ ⟨_, hz'⟩ = -χ z := by
  let γ : Z := ⟨P.corootSign, hγ⟩
  have he := P.reflectionRepresentative_conj_eq_corootSign_mul hz hE
  have hz' : P.reflectionRepresentative * (z : G) * P.reflectionRepresentative⁻¹ ∈ Z := by
    rw [he]
    exact Z.mul_mem hγ z.property
  refine ⟨hz', ?_⟩
  have hprod : (⟨_, hz'⟩ : Z) = γ * z := Subtype.ext he
  rw [hprod, map_mul, hχ, neg_one_mul]

end Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
