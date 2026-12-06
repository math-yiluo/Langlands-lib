import Langlands.Shimura.PEL.HarrisKottwitzNormOneExponential
import Langlands.Shimura.PEL.HarrisKottwitzNormOneTransport
import Langlands.Shimura.Unitary.HarrisUnitaryCompactIntertwiner

/-! # Exponential transport for the Harris norm-one chart -/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

universe u v w j h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {J : Type j} (e : (E →+* ℝ) ≃ J)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "τ" => (σ).baseChange ℝ
local notation "ν" => (τ).lieMultiplier D.injective_algebraMap_real
local notation "B" => ℝ ⊗[ℚ] A
local notation "M" => I → Matrix (Fin n) (Fin n) ℂ
local notation "p" => (τ).unitaryLieProjection D.injective_algebraMap_real
local notation "φ" => D.complexLieChartEquiv C
local notation "pL" => harrisUnitaryLieProjection n I
local notation "em" => D.realMatrixEquiv C
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "U" => HarrisUnitaryGroup n J (e d)

/-- Remove the split scalar direction in the complex chart and relabel the real places. -/
def harrisReindexedUnitaryLieProjection :
    D.complexLieAlgebra →ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n J :=
  (harrisUnitaryLiePlaceReindex e).toLieHom.comp ((pL).comp (φ).toLieHom)

theorem harrisReindexedUnitaryLieProjection_tmul_matrices (X : D.realLieAlgebra) (i : J) :
    (harrisReindexedUnitaryLieProjection D C e ((1 : ℂ) ⊗ₜ[ℝ] X)).matrices i =
      (em) ((p X).val : B) (e.symm i) := by
  have he : (pL (φ ((1 : ℂ) ⊗ₜ[ℝ] X))).matrices = (em) ((p X).val : B) := by
    rw [D.complexLieChartEquiv_tmul C, one_smul]
    change (em) (X : B) - ((ν X : ℂ) / 2) • (1 : M) =
      (em) ((X : B) - algebraMap ℝ B (ν X / 2))
    rw [_root_.map_sub, (em).commutes, Algebra.algebraMap_eq_smul_one]
    rw [← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
  exact congrFun he (e.symm i)

theorem harrisReindexedUnitaryLieProjection_tmul_mem_realForm (X : D.realLieAlgebra) :
    harrisReindexedUnitaryLieProjection D C e ((1 : ℂ) ⊗ₜ[ℝ] X) ∈
      harrisUnitaryRealForm n J (e d) := by
  apply (harrisUnitaryLiePlaceReindex_mem_realForm_iff e _).2
  apply harrisUnitaryLieProjection_mem_realForm
  change (φ) ((1 : ℂ) ⊗ₜ[ℝ] X) ∈ harrisRealForm n I d
  rw [← D.complexLieChartEquiv_image_realForm C]
  exact ⟨_, ⟨X, rfl⟩, rfl⟩

/-- The norm-one chart intertwines the projected similitude exponential with the
matrix unitary exponential at the corresponding places. -/
theorem harrisReindexedNormOneChart_pointsExp
    (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ)) (X : D.realLieAlgebra) (t : ℝ) :
    harrisReindexedNormOneChart D C e hpos (normOnePointsExp D C (t • p X)) =
      harrisUnitaryExpCurve (harrisReindexedUnitaryLieProjection D C e ((1 : ℂ) ⊗ₜ[ℝ] X))
        (harrisReindexedUnitaryLieProjection_tmul_mem_realForm D C e X) t := by
  apply Subtype.ext
  apply Units.ext
  funext i
  let k := e.symm i
  let g := normOnePointsExp D C (t • p X)
  let U₀ := harrisNormOneChart D C hpos g
  let Y := harrisReindexedUnitaryLieProjection D C e ((1 : ℂ) ⊗ₜ[ℝ] X)
  have he := congrArg (fun a : HarrisRealGroup n I d => a.val.1.val k)
    (harrisNormOneChart_apply D C hpos g)
  change U₀.val.val k = (em) (D.realExp C (t • ((p X).val : B))) k at he
  change (harrisUnitaryPlaceReindex e U₀).val.val i = NormedSpace.exp (t • Y.matrices i)
  rw [harrisUnitaryPlaceReindex_component, show e.symm i = k from rfl, he,
    D.realMatrixEquiv_realExp C]
  let ev := Pi.evalRingHom (fun _ : I => Matrix (Fin n) (Fin n) ℂ) k
  have hexp := NormedSpace.map_exp ev (continuous_apply k) ((em) (t • ((p X).val : B)))
  change NormedSpace.exp ((em) (t • ((p X).val : B))) k =
    NormedSpace.exp ((em) (t • ((p X).val : B)) k) at hexp
  have hs : (em) (t • ((p X).val : B)) = t • (em) ((p X).val : B) :=
    (em).toLinearMap.map_smul t ((p X).val : B)
  rw [hexp, hs]
  change NormedSpace.exp (t • (em) ((p X).val : B) k) = NormedSpace.exp (t • Y.matrices i)
  rw [show Y.matrices i = _ from harrisReindexedUnitaryLieProjection_tmul_matrices D C e X i]

variable {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The derivative of the transported orbit is the derivative from the unitary
factor plus that from the positive scalar character. -/
theorem hasDerivAt_transportNormOneAction_pointsExp
    (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ))
    (χ : Subgroup.center G →* ℂˣ) (π : U →* (V →L[ℂ] V))
    (X : D.realLieAlgebra) (s : ℂ) (x y : V)
    (hχ : HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0)
    (hπ : HasDerivAt (fun t => π (harrisUnitaryExpCurve
      (harrisReindexedUnitaryLieProjection D C e ((1 : ℂ) ⊗ₜ[ℝ] X))
      (harrisReindexedUnitaryLieProjection_tmul_mem_realForm D C e X) t) x) y 0) :
    HasDerivAt (fun t : ℝ => transportNormOneAction σ (harrisReindexedNormOneChart D C e hpos)
      χ π (D.pointsExp C (t • X)) x) (y + ((φ ((1 : ℂ) ⊗ₜ[ℝ] X)).factor / 2 * s) • x) 0 := by
  let η := harrisReindexedNormOneChart D C e hpos
  let π₁ := π.comp η.toMonoidHom
  have h₁ : HasDerivAt (fun t : ℝ => π₁ (normOnePointsExp D C (t • p X)) x) y 0 := by
    change HasDerivAt (fun t : ℝ => π (η (normOnePointsExp D C (t • p X))) x) y 0
    simpa only [η, harrisReindexedNormOneChart_pointsExp D C e hpos X] using hπ
  rw [D.complexLieChartEquiv_tmul C, one_smul, HarrisLieAlgebra.factor_mk]
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, η, π₁, transportNormOneAction] using
    harrisNormOneExponentialDerivative D C χ π₁ s X x y hχ h₁

end Langlands.Shimura.KottwitzReal
