import Langlands.Shimura.PEL.HarrisNormOneGlobalCartanParameters
import Langlands.Shimura.Unitary.HarrisUnitaryReindex

/-! # Transport of Cartan coordinates to the Harris norm-one group -/

noncomputable section

open Algebra NumberField
open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {J : Type} [Fintype J] [DecidableEq J] (re : (E →+* ℝ) ≃ J)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "M'" => (J → Matrix (Fin n) (Fin n) ℂ)
local notation "S" => HarrisUnitaryLieModel n J (re d)
local notation "U" => HarrisUnitaryGroup n J (re d)
local notation "G₁" => normOne D.rationalInvolution
local notation "𝔧" => normOneMatrixLie D C
local notation "e" => (D.harrisNormOneGroupChart C).trans (harrisUnitaryReindex re d)
local notation "ρ" => normOneMatrixRealization D C
local notation "exp₁" => harrisNormOneMatrixExponential D C

/-- Inverse reindexed multiplier-one chart, included into the norm-one group. -/
def harrisNormOneReindexedUnitaryInclusion : U →* G₁ :=
  (normOneUnitary D.rationalInvolution).subtype.comp
    (e).symm.toMulEquiv.toMonoidHom

local notation "ι" => harrisNormOneReindexedUnitaryInclusion D C re

omit [Fintype J] in
theorem normOneMatrixRealization_reindexedUnitaryInclusion (g : U) :
    ρ (ι g) = (harrisMatrixReindex re n).symm (harrisUnitaryMatrix g) := by
  let g' := (harrisUnitaryReindex re d).symm g
  let a := (D.harrisNormOneGroupChart C).symm g'
  change pointMatrices D C a.val.val = _
  calc
    _ = harrisUnitaryMatrix (D.harrisNormOneGroupChart C a) := rfl
    _ = harrisUnitaryMatrix g' := by
      rw [show D.harrisNormOneGroupChart C a = g' from ContinuousMulEquiv.apply_symm_apply _ _]
    _ = _ := harrisUnitaryReindex_symm_val re d g

/-- The underlying real Lie inclusion is inverse reindexing of skew matrices. -/
def harrisNormOneReindexedLieInclusion : S →ₗ[ℝ] 𝔧 :=
  ((harrisMatrixReindex re n).symm.toLinearMap.comp (S).subtype).codRestrict 𝔧 fun X =>
    (mem_normOneMatrixLie_iff D C).mpr
      (harrisMatrixReindex_symm_skew re d (X : M') (mem_harrisUnitaryLieModel_iff.mp X.property))

local notation "j" => harrisNormOneReindexedLieInclusion D C re

@[simp]
theorem harrisNormOneReindexedLieInclusion_coe (X : S) :
    (j X : M) = (harrisMatrixReindex re n).symm (X : M') := rfl

theorem harrisNormOneReindexedLieInclusion_injective : Function.Injective j := by
  intro X Y h
  exact Subtype.ext ((harrisMatrixReindex re n).symm.injective (congrArg Subtype.val h))

/-- The reindexed multiplier-one chart intertwines the matrix exponentials. -/
def HarrisNormOneReindexedExponentialStatement : Prop :=
  ∀ X : S, exp₁ (j X) = ι (harrisUnitaryExp n J (re d) X)

theorem harrisNormOneReindexedExponential : HarrisNormOneReindexedExponentialStatement D C re := by
  intro X
  apply (isClosedEmbedding_normOneMatrixUnit D C).injective
  apply Units.ext
  change ρ (exp₁ (j X)) = ρ (ι (harrisUnitaryExp n J (re d) X))
  rw [normOneMatrixRealization_exponential, harrisNormOneReindexedLieInclusion_coe,
    normOneMatrixRealization_reindexedUnitaryInclusion]
  exact (harrisUnitaryReindex_symm_exp_matrix d re X).symm

/-- A flat real coordinate system indexed by the place and diagonal entry. -/
def harrisCartanParameterReindex {m : ℕ} (e₀ : Fin m ≃ J × Fin n) :
    (Fin m → ℝ) ≃ₗ[ℝ] (J → Fin n → ℝ) where
  toFun x v i := x (e₀.symm (v, i))
  invFun x i := x (e₀ i).1 (e₀ i).2
  left_inv x := funext fun i => congrArg x (e₀.symm_apply_apply i)
  right_inv x := by
    funext v i
    change x (e₀ (e₀.symm (v, i))).1 (e₀ (e₀.symm (v, i))).2 = x v i
    rw [e₀.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype J] [DecidableEq J] in
@[simp]
theorem harrisCartanParameterReindex_apply {m : ℕ} (e₀ : Fin m ≃ J × Fin n)
    (x : Fin m → ℝ) (v : J) (i : Fin n) :
    harrisCartanParameterReindex e₀ x v i = x (e₀.symm (v, i)) := rfl

end Langlands.Shimura.KottwitzReal
