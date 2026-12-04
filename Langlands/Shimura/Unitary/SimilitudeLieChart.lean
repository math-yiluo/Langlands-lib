import Langlands.Shimura.Unitary.HarrisTangentCurves
import Langlands.Shimura.Unitary.SimilitudeHarishChandraPair
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # The complex Lie algebra in the Harris matrix chart -/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.CentralSimpleUnitaryData

attribute [local instance 100] LieRing.ofAssociativeRing

local instance (n : ℕ) (I : Type*) : Algebra ℝ (HarrisLieAlgebra n I) :=
  inferInstanceAs (Algebra ℝ (ℂ × (I → Matrix (Fin n) (Fin n) ℂ)))

local instance (n : ℕ) (I : Type*) : IsScalarTower ℝ ℂ (HarrisLieAlgebra n I) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (ℂ × (I → Matrix (Fin n) (Fin n) ℂ)))

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "B" => ℝ ⊗[ℚ] A
local notation "H" => HarrisLieAlgebra n I
local notation "τ" => D.rationalInvolution.baseChange ℝ
local notation "ν" => (τ).lieMultiplier D.injective_algebraMap_real
local notation "e" => D.realMatrixEquiv C
local notation "s" => harrisLieConjugation n I d

private def realLieChart : D.realLieAlgebra →ₗ[ℝ] H where
  toFun X := HarrisLieAlgebra.mk (ν X : ℂ) (e X)
  map_add' X Y := by
    apply HarrisLieAlgebra.ext
    · change ((ν (X + Y) : ℝ) : ℂ) = (ν X : ℂ) + (ν Y : ℂ)
      rw [map_add, Complex.ofReal_add]
    · exact (e).map_add (X : B) (Y : B)
  map_smul' t X := by
    apply HarrisLieAlgebra.ext
    · change ((ν (t • X) : ℝ) : ℂ) = (t : ℂ) * (ν X : ℂ)
      rw [map_smul, smul_eq_mul, Complex.ofReal_mul]
    · exact (e).toLinearEquiv.map_smul t (X : B)

private theorem realLieChart_injective : Function.Injective (realLieChart D C) := by
  intro X Y h
  exact Subtype.ext ((e).injective (congrArg HarrisLieAlgebra.matrices h))

private theorem realLieChart_mem_realForm (X : D.realLieAlgebra) :
    realLieChart D C X ∈ harrisRealForm n I d := by
  change (ν X : ℂ).im = 0 ∧ e X + harrisArchimedeanInvolution n I d (e X) =
    algebraMap ℝ (I → Matrix (Fin n) (Fin n) ℂ) (ν X : ℂ).re
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re, ← D.realMatrixEquiv_involution C, ← map_add (e),
    (τ).add_apply_eq_lieMultiplier D.injective_algebraMap_real, (e).commutes]

private theorem exists_realLieChart_eq {x : H} (hx : x ∈ harrisRealForm n I d) :
    ∃ X : D.realLieAlgebra, realLieChart D C X = x := by
  let Y : B := (e).symm x.matrices
  have hY : e Y = x.matrices := (e).apply_symm_apply _
  have hReal : (Y : B) + τ Y = algebraMap ℝ B x.factor.re := by
    apply (e).injective
    rw [map_add (e), D.realMatrixEquiv_involution C, hY, (e).commutes]
    exact hx.2
  let X : D.realLieAlgebra := ⟨Y, x.factor.re, hReal⟩
  refine ⟨X, HarrisLieAlgebra.ext ?_ hY⟩
  change (ν X : ℂ) = x.factor
  rw [(τ).lieMultiplier_eq D.injective_algebraMap_real X hReal]
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im, hx.1]

private theorem realLieChart_lie (X Y : D.realLieAlgebra) :
    realLieChart D C ⁅X, Y⁆ = ⁅realLieChart D C X, realLieChart D C Y⁆ := by
  apply HarrisLieAlgebra.ext
  · change (ν ⁅X, Y⁆ : ℂ) = (ν X : ℂ) * (ν Y : ℂ) - (ν Y : ℂ) * (ν X : ℂ)
    rw [(τ).lieMultiplier_lie, Complex.ofReal_zero, mul_comm (ν X : ℂ), sub_self]
  · change e ((X : B) * Y - Y * X) = e X * e Y - e Y * e X
    rw [map_sub (e), map_mul (e), map_mul (e)]

private def complexLieChartHom : D.complexLieAlgebra →ₗ⁅ℂ⁆ H where
  toLinearMap := (realLieChart D C).liftBaseChange ℂ
  map_lie' {x y} := by
    let f := (realLieChart D C).liftBaseChange ℂ
    change f ⁅x, y⁆ = ⁅f x, f y⁆
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ => simp only [add_lie, map_add, hx₁, hx₂]
    | tmul z X =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ =>
        have hl : ⁅z ⊗ₜ[ℝ] X, y₁ + y₂⁆ = ⁅z ⊗ₜ[ℝ] X, y₁⁆ + ⁅z ⊗ₜ[ℝ] X, y₂⁆ :=
          lie_add (z ⊗ₜ[ℝ] X) y₁ y₂
        calc f ⁅z ⊗ₜ[ℝ] X, y₁ + y₂⁆ = f ⁅z ⊗ₜ[ℝ] X, y₁⁆ + f ⁅z ⊗ₜ[ℝ] X, y₂⁆ := by
              rw [hl, map_add]
          _ = ⁅f (z ⊗ₜ[ℝ] X), f y₁⁆ + ⁅f (z ⊗ₜ[ℝ] X), f y₂⁆ := by rw [hy₁, hy₂]
          _ = ⁅f (z ⊗ₜ[ℝ] X), f (y₁ + y₂)⁆ := by rw [map_add, lie_add]
      | tmul w Y =>
        simp only [f, LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.liftBaseChange_tmul,
          smul_lie, lie_smul, smul_smul, realLieChart_lie]
        rw [mul_comm z w]

private theorem complexLieChartHom_tmul (z : ℂ) (X : D.realLieAlgebra) :
    complexLieChartHom D C (z ⊗ₜ[ℝ] X) = z • realLieChart D C X := rfl

omit [IsScalarTower E F A] in
private theorem exists_complexLieAlgebra_eq (x : D.complexLieAlgebra) :
    ∃ X Y : D.realLieAlgebra, x = (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y := by
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    refine ⟨z.re • X, z.im • X, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    simpa only [Algebra.smul_def, Complex.coe_algebraMap, mul_one] using z.re_add_im.symm
  | add x y hx hy =>
    obtain ⟨X, Y, rfl⟩ := hx
    obtain ⟨X', Y', rfl⟩ := hy
    refine ⟨X + X', Y + Y', ?_⟩
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
    abel

private theorem complexLieChartHom_injective : Function.Injective (complexLieChartHom D C) := by
  change Function.Injective (complexLieChartHom D C).toLinearMap
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm _ bot_le
  intro x hx
  rw [LinearMap.mem_ker] at hx
  obtain ⟨X, Y, rfl⟩ := D.exists_complexLieAlgebra_eq x
  have he : realLieChart D C X + Complex.I • realLieChart D C Y = 0 := by
    simpa only [LieHom.coe_toLinearMap, map_add, complexLieChartHom_tmul, one_smul] using hx
  have hc := congrArg s he
  have hfix (T : D.realLieAlgebra) : s (realLieChart D C T) = realLieChart D C T :=
    (harrisRealForm_iff_conjugation_eq _).mp (realLieChart_mem_realForm D C T)
  rw [map_add, map_smulₛₗ, hfix, hfix, map_zero,
    show starRingEnd ℂ Complex.I = -Complex.I from Complex.conj_I] at hc
  have hy : (2 : ℂ) • (Complex.I • realLieChart D C Y) = 0 := by
    calc
      _ = (realLieChart D C X + Complex.I • realLieChart D C Y) -
          (realLieChart D C X + (-Complex.I) • realLieChart D C Y) := by
            rw [two_smul, neg_smul]
            abel
      _ = 0 := by rw [he, hc, sub_zero]
  have hy' : realLieChart D C Y = 0 :=
    (smul_eq_zero.mp ((smul_eq_zero.mp hy).resolve_left (by norm_num))).resolve_left Complex.I_ne_zero
  have hX : X = 0 := realLieChart_injective D C (by simpa [hy'] using he)
  have hY : Y = 0 := realLieChart_injective D C (by simpa using hy')
  simp [hX, hY]

private theorem complexLieChartHom_surjective : Function.Surjective (complexLieChartHom D C) := by
  change Function.Surjective (complexLieChartHom D C).toLinearMap
  apply LinearMap.range_eq_top.mp
  apply _root_.eq_top_iff.mpr
  rw [← @harrisRealForm_span n _ _ d]
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨X, hX⟩ := exists_realLieChart_eq D C hx
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] X, ?_⟩
  change complexLieChartHom D C ((1 : ℂ) ⊗ₜ[ℝ] X) = x
  rw [complexLieChartHom_tmul, one_smul]
  exact hX

/-- In the Harris matrix chart the complex Lie algebra has coordinates given by
the differential of the multiplier and the real matrix chart, extended linearly
over the complex numbers. -/
def complexLieChartEquiv : D.complexLieAlgebra ≃ₗ⁅ℂ⁆ H :=
  LieEquiv.ofBijective (complexLieChartHom D C)
    ⟨complexLieChartHom_injective D C, complexLieChartHom_surjective D C⟩

theorem complexLieChartEquiv_tmul (z : ℂ) (X : D.realLieAlgebra) :
    D.complexLieChartEquiv C (z ⊗ₜ[ℝ] X) = z • HarrisLieAlgebra.mk (ν X : ℂ) (e X) := rfl

theorem complexLieChartEquiv_image_realForm :
    D.complexLieChartEquiv C '' (D.archimedeanPair C).realForm = harrisRealForm n I d := by
  ext x
  constructor
  · rintro ⟨_, ⟨X, rfl⟩, rfl⟩
    change complexLieChartHom D C ((1 : ℂ) ⊗ₜ[ℝ] X) ∈ harrisRealForm n I d
    rw [complexLieChartHom_tmul, one_smul]
    exact realLieChart_mem_realForm D C X
  · intro hx
    obtain ⟨X, hX⟩ := exists_realLieChart_eq D C hx
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] X, ⟨X, rfl⟩, ?_⟩
    change complexLieChartHom D C ((1 : ℂ) ⊗ₜ[ℝ] X) = x
    rw [complexLieChartHom_tmul, one_smul]
    exact hX

end Langlands.Shimura.CentralSimpleUnitaryData
