import Langlands.Shimura.PEL.HarrisKottwitzNormOneAction
import Langlands.Shimura.Unitary.SimilitudeCentralScalarDerivative
import Langlands.Shimura.Unitary.SimilitudeLieSplitting
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The norm-one component of the Harris similitude exponential -/

noncomputable section

open NumberField Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution hiding map_one

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => (σ).Points ℝ
local notation "G₁" => normOne σ
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "τ" => (σ).baseChange ℝ
local notation "ν" => (τ).lieMultiplier D.injective_algebraMap_real
local notation "𝔲₀" => ((τ).lieMultiplierHom D.injective_algebraMap_real).ker
local notation "p" => (τ).unitaryLieProjection D.injective_algebraMap_real

private theorem multiplier_pointsExp_of_zero {X : D.realLieAlgebra} (hX : ν X = 0) :
    multiplier σ (D.pointsExp C X) = 1 := by
  apply Units.ext
  change Real.exp (ν X) = 1
  rw [hX, Real.exp_zero]

/-- Exponentiation of a real infinitesimal multiplier-zero direction into the actual
norm-one group. -/
def normOnePointsExp (X : 𝔲₀) : G₁ :=
  ⟨D.pointsExp C X.val, by
    change (multiplier σ (D.pointsExp C X.val)) ^ 2 = 1
    rw [multiplier_pointsExp_of_zero D C (show ν X.val = 0 from X.property), one_pow]⟩

@[simp]
theorem normOnePointsExp_zero : normOnePointsExp D C 0 = 1 :=
  Subtype.ext (D.pointsExp_zero C)

/-- The exponential factors by the positive scalar of half the infinitesimal multiplier
and the exponential of the projected direction. -/
theorem pointsExp_split_normOne (X : D.realLieAlgebra) (t : ℝ) :
    D.pointsExp C (t • X) =
      scalarPoint σ (positiveRealScalarExp (t * (ν X / 2))).val *
        (normOnePointsExp D C (t • p X)).val := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    have hX : (X : B) = algebraMap ℝ B (ν X / 2) + ((p X).val : B) := by
      change (X : B) = algebraMap ℝ B (ν X / 2) + ((X : B) - algebraMap ℝ B (ν X / 2))
      abel
    have hscalar : t • algebraMap ℝ B (ν X / 2) = algebraMap ℝ B (t * (ν X / 2)) := by
      rw [Algebra.smul_def, ← _root_.map_mul]
    have ht : ((t • X : D.realLieAlgebra) : B) =
        algebraMap ℝ B (t * (ν X / 2)) + ((t • p X).val : B) := by
      change t • (X : B) = algebraMap ℝ B (t * (ν X / 2)) + t • ((p X).val : B)
      have h := congrArg (fun Y : B => t • Y) hX
      simpa only [smul_add, hscalar] using h
    change D.realExp C ((t • X : D.realLieAlgebra) : B) =
      algebraMap ℝ B (Real.exp (t * (ν X / 2))) * D.realExp C ((t • p X).val : B)
    rw [ht, D.realExp_add_of_commute C (Algebra.commutes _ _), D.realExp_algebraMap]
  · change multiplier σ (D.pointsExp C (t • X)) =
      multiplier σ (scalarPoint σ (positiveRealScalarExp (t * (ν X / 2))).val *
        (normOnePointsExp D C (t • p X)).val)
    rw [_root_.map_mul, multiplier_scalarPoint,
      show multiplier σ (normOnePointsExp D C (t • p X)).val = 1 from
        multiplier_pointsExp_of_zero D C (show ν (t • p X).val = 0 from (t • p X).property),
      mul_one]
    apply Units.ext
    change Real.exp (ν (t • X)) = (Real.exp (t * (ν X / 2))) ^ 2
    rw [map_smul, smul_eq_mul, pow_two, ← Real.exp_add]
    congr 1
    ring

theorem scale_pointsExp (X : D.realLieAlgebra) (t : ℝ) :
    scale σ (D.pointsExp C (t • X)) = (positiveRealScalarExp (t * (ν X / 2))).val := by
  rw [pointsExp_split_normOne D C, scale_mul, scale_scalarPoint, scale_normOne, mul_one]

theorem normalized_pointsExp (X : D.realLieAlgebra) (t : ℝ) :
    normalized σ (D.pointsExp C (t • X)) = normOnePointsExp D C (t • p X) := by
  rw [pointsExp_split_normOne D C, normalized_scalarPoint_mul_normOne]

variable {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "End" => (V →L[ℂ] V)

/-- The derivative in the ambient norm of an extended orbit along a similitude
exponential is the sum of the derivative along its norm-one part and the scalar
character derivative. -/
def HarrisNormOneExponentialDerivativeStatement (χ : Subgroup.center G →* ℂˣ)
    (π : G₁ →* End) : Prop :=
  ∀ (s : ℂ) (X : D.realLieAlgebra) (x y : V),
    HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0 →
    HasDerivAt (fun t : ℝ => π (normOnePointsExp D C (t • p X)) x) y 0 →
    HasDerivAt (fun t : ℝ => extendNormOneAction σ χ π (D.pointsExp C (t • X)) x)
      (y + (((ν X / 2 : ℝ) : ℂ) * s) • x) 0

theorem harrisNormOneExponentialDerivative (χ : Subgroup.center G →* ℂˣ)
    (π : G₁ →* End) : HarrisNormOneExponentialDerivativeStatement D C χ π := by
  intro s X x y hχ hy
  let c : ℝ := ν X / 2
  have hscalar : HasDerivAt
      (fun t : ℝ => (χ (scalarCentral σ (positiveRealScalarExp (t * c)).val) : ℂ))
      ((c : ℂ) * s) 0 := by
    have h := hχ.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).mul_const c) (zero_mul c).symm
    simpa only [Function.comp_def, id_eq, one_mul, Complex.real_smul] using h
  have hzero : (χ (scalarCentral σ (positiveRealScalarExp 0).val) : ℂ) = 1 := by
    rw [positiveRealScalarExp_zero]
    change (χ (scalarCentral σ (1 : ℝˣ)) : ℂ) = 1
    have h : scalarCentral σ (1 : ℝˣ) = 1 := Subtype.ext ((scalarPoint σ).map_one)
    rw [h, _root_.map_one, Units.val_one]
  have horbit := hscalar.smul hy
  have hval : π (normOnePointsExp D C ((0 : ℝ) • p X)) x = x := by
    rw [zero_smul, normOnePointsExp_zero, _root_.map_one]
    rfl
  rw [zero_mul, hzero, one_smul, hval] at horbit
  convert horbit using 1
  funext t
  rw [extendNormOneAction_apply, smul_apply, scale_pointsExp,
    normalized_pointsExp]
  rfl

end Langlands.Shimura.KottwitzReal
