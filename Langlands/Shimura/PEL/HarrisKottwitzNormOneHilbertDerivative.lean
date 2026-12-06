import Langlands.Shimura.PEL.HarrisKottwitzNormOneExponential
import Langlands.Shimura.PEL.HarrisKottwitzNormOneGKExtension
import Langlands.Shimura.Unitary.HarrisUnitaryCompactIntertwiner

/-! # The norm derivative of the extended Harris Hilbert action in the signature chart -/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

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

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "σ" => D.rationalInvolution
local notation "σR" => (σ).baseChange ℝ
local notation "σm" => harrisArchimedeanInvolution n I d
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "U" => ↥((σm).unitary)
local notation "ν" => (σR).lieMultiplier D.injective_algebraMap_real
local notation "𝔲₀" => ((σR).lieMultiplierHom D.injective_algebraMap_real).ker
local notation "p" => (σR).unitaryLieProjection D.injective_algebraMap_real
local notation "pL" => harrisUnitaryLieProjection n I
local notation "e" => D.realMatrixEquiv C
local notation "φ" => D.complexLieChartEquiv C

/-- In the positive-multiplier range the norm-one group is the signature unitary product. -/
def harrisNormOneGroupChart (hr : 3 ≤ n ∨ ∃ i, i ≠ d) : G₁ ≃* U :=
  (D.normOneUnitaryEquiv C hr).trans
    (unitaryEquiv σR σm (e) (D.realMatrixEquiv_involution C))

/-- The matrix direction associated to a real infinitesimal multiplier-zero element. -/
def harrisNormOneLieDirection (X : 𝔲₀) : HarrisUnitaryLieAlgebra n I :=
  HarrisUnitaryLieAlgebra.mk (e (X.val : B))

theorem harrisNormOneLieDirection_mem_realForm (X : 𝔲₀) :
    harrisNormOneLieDirection D C X ∈ harrisUnitaryRealForm n I d := by
  change e (X.val : B) + (σm) (e (X.val : B)) = 0
  rw [← D.realMatrixEquiv_involution C, ← map_add,
    ((σR).mem_lieMultiplierHom_ker_iff D.injective_algebraMap_real X.val).mp X.property,
    map_zero]

theorem harrisUnitaryLieProjection_complexChart_tmul (X : D.realLieAlgebra) :
    pL (φ ((1 : ℂ) ⊗ₜ[ℝ] X)) = harrisNormOneLieDirection D C (p X) := by
  apply HarrisUnitaryLieAlgebra.ext
  rw [D.complexLieChartEquiv_tmul C, one_smul]
  change e (X : B) - (((ν X : ℝ) : ℂ) / 2) • (1 : M) =
    e ((p X).val : B)
  rw [coe_unitaryLieProjection]
  change e (X : B) - (((ν X : ℝ) : ℂ) / 2) • (1 : M) =
    e ((X : B) - algebraMap ℝ B (ν X / 2))
  rw [map_sub, AlgEquiv.commutes, ← Algebra.algebraMap_eq_smul_one,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
  rfl

theorem harrisNormOneGroupChart_pointsExp (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (X : 𝔲₀) (t : ℝ) :
    harrisNormOneGroupChart D C hr (normOnePointsExp D C (t • X)) =
      harrisUnitaryExpCurve (harrisNormOneLieDirection D C X)
        (harrisNormOneLieDirection_mem_realForm D C X) t := by
  apply Subtype.ext
  apply Units.ext
  funext i
  change e (D.realExp C ((t • X).val : B)) i =
    NormedSpace.exp (t • e (X.val : B) i)
  rw [D.realMatrixEquiv_realExp C]
  have hExp : NormedSpace.exp (e ((t • X).val : B)) i =
      NormedSpace.exp (e ((t • X).val : B) i) :=
    NormedSpace.map_exp
      (Pi.evalRingHom (fun _ : I => Matrix (Fin n) (Fin n) ℂ) i)
      (continuous_apply i) (e ((t • X).val : B))
  rw [hExp]
  change NormedSpace.exp (e (t • (X.val : B)) i) =
    NormedSpace.exp (t • e (X.val : B) i)
  rw [map_smul]
  rfl

variable {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "End" => (V →L[ℂ] V)
local notation "L₁" => HarrisUnitaryLieAlgebra n I

/-- Norm differentiation in the signature unitary group and in the scalar
character gives norm differentiation of the extended action. -/
def HarrisNormOneHilbertDerivativeStatement (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    (χ : Subgroup.center G →* ℂˣ) (π : G₁ →* End) (S : Submodule ℂ V)
    (s : ℂ) (ξ : L₁ →ₗ⁅ℂ⁆ Module.End ℂ S) : Prop :=
  HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0 →
  (∀ (Y : L₁) (hY : Y ∈ harrisUnitaryRealForm n I d) (x : S),
    HasDerivAt
      (fun t : ℝ => π ((harrisNormOneGroupChart D C hr).symm
        (harrisUnitaryExpCurve Y hY t)) (x : V))
      (ξ Y x : V) 0) →
  ∀ (X : D.realLieAlgebra) (x : S),
    HasDerivAt (fun t : ℝ => extendNormOneAction σ χ π (D.pointsExp C (t • X)) (x : V))
      (extendNormOneLieAction D C s ξ ((1 : ℂ) ⊗ₜ[ℝ] X) x : V) 0

theorem harrisNormOneHilbertDerivative (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    (χ : Subgroup.center G →* ℂˣ) (π : G₁ →* End) (S : Submodule ℂ V)
    (s : ℂ) (ξ : L₁ →ₗ⁅ℂ⁆ Module.End ℂ S) :
    HarrisNormOneHilbertDerivativeStatement D C hr χ π S s ξ := by
  intro hχ hξ X x
  let Y := harrisNormOneLieDirection D C (p X)
  have hY : Y ∈ harrisUnitaryRealForm n I d :=
    harrisNormOneLieDirection_mem_realForm D C (p X)
  have hChart (t : ℝ) :
      (harrisNormOneGroupChart D C hr).symm (harrisUnitaryExpCurve Y hY t) =
        normOnePointsExp D C (t • p X) := by
    change (harrisNormOneGroupChart D C hr).symm
      (harrisUnitaryExpCurve (harrisNormOneLieDirection D C (p X)) hY t) = _
    rw [← harrisNormOneGroupChart_pointsExp D C hr, MulEquiv.symm_apply_apply]
  have hOrbit : HasDerivAt (fun t : ℝ => π (normOnePointsExp D C (t • p X)) (x : V))
      (ξ Y x : V) 0 := by
    simpa only [hChart] using hξ Y hY x
  have h := harrisNormOneExponentialDerivative D C χ π s X (x : V) (ξ Y x : V) hχ hOrbit
  have hFactor : (φ ((1 : ℂ) ⊗ₜ[ℝ] X)).factor = (ν X : ℂ) := by
    rw [D.complexLieChartEquiv_tmul C, one_smul]
    rfl
  change HasDerivAt _
    ((ξ (pL (φ ((1 : ℂ) ⊗ₜ[ℝ] X))) x +
      ((φ ((1 : ℂ) ⊗ₜ[ℝ] X)).factor / 2 * s) • x : S) : V) 0
  rw [harrisUnitaryLieProjection_complexChart_tmul, hFactor]
  simpa only [Submodule.coe_add, Submodule.coe_smul, Complex.ofReal_div,
    Complex.ofReal_ofNat] using h

end Langlands.Shimura.KottwitzReal
