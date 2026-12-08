import Langlands.Representation.Shahidi.JacquetTensorContraction
import Langlands.Representation.Shahidi.LeviJacquetInductionStages

/-!
# Jacquet integrands for the two bracketings of three blocks

The scalar integrand on the product of the two rectangles is obtained by
evaluating the inner section in the selected tensor factor. The stabilized
inner integral on every slice is the two-block outer integrand with the
stabilized inner functional as an inducing form.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

local notation "Mat[" r ", " s "]" => Matrix (Fin r) (Fin s) (PadicField.Carrier F)
local notation "Levi[" r ", " s "]" =>
  upperUnipotent r (PadicField.Carrier F) × upperUnipotent s (PadicField.Carrier F)

local instance nestedJacquetTopologicalSpace : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance nestedJacquetValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance nestedJacquetIsNonarchimedeanLocalField : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance nestedJacquetMeasurableSpace : MeasurableSpace F.Carrier := borel _
local instance nestedJacquetBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩

variable {V₁ V₂ V₃ : Type (max uF uV)}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup V₃] [Module ℂ V₃]
variable (π₁ : Representation ℂ (GeneralLinear (a + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (b + 1) F.Carrier) V₂)
  (π₃ : Representation ℂ (GeneralLinear (c + 1) F.Carrier) V₃)
variable (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (ℓ₃ : V₃ →ₗ[ℂ] ℂ)

/-- Evaluation at a fixed group element in the two-block realization. -/
def twoBlockEvalLinear {m n : ℕ} {V W : Type uV}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V)
    (τ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W)
    (g : GeneralLinear (m + 1 + (n + 1)) F.Carrier) :
    TwoBlockInducedCarrier F m n π τ →ₗ[ℂ] PiTensorProduct ℂ (pairCarrier V W) where
  toFun f := twoBlockEval F m n π τ f g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem twoBlockEvalLinear_apply {m n : ℕ} {V W : Type uV}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V)
    (τ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W)
    (g : GeneralLinear (m + 1 + (n + 1)) F.Carrier)
    (f : TwoBlockInducedCarrier F m n π τ) :
    twoBlockEvalLinear F π τ g f = twoBlockEval F m n π τ f g := rfl

local notation "π₁₂" => twoBlockInduced F a b π₁ π₂
local notation "π₂₃" => twoBlockInduced F b c π₂ π₃

/-- The nested integrand of `((π₁ × π₂) × π₃)`, with the outer coordinate first. -/
def leftNestedJacquetIntegrand
    (f : TwoBlockInducedCarrier F (a + 1 + b) c π₁₂ π₃)
    (Y : Mat[c + 1, (a + 1) + (b + 1)]) (Z : Mat[b + 1, a + 1]) : ℂ :=
  intertwiningJacquetKernel (a + 1 + b) c ψ Y * intertwiningJacquetKernel a b ψ Z *
    pairFunctional ((pairFunctional ℓ₁ ℓ₂).comp
      (twoBlockEvalLinear F π₁ π₂ (twoBlockCellPoint F a b Z))) ℓ₃
      (twoBlockRestriction F (a + 1 + b) c π₁₂ π₃ f Y)

/-- The nested integrand of `(π₁ × (π₂ × π₃))`, with the outer coordinate first. -/
def rightNestedJacquetIntegrand
    (f : TwoBlockInducedCarrier F a (b + 1 + c) π₁ π₂₃)
    (Z : Mat[(b + 1) + (c + 1), a + 1]) (X : Mat[c + 1, b + 1]) : ℂ :=
  intertwiningJacquetKernel a (b + 1 + c) ψ Z * intertwiningJacquetKernel b c ψ X *
    pairFunctional ℓ₁ ((pairFunctional ℓ₂ ℓ₃).comp
      (twoBlockEvalLinear F π₂ π₃ (twoBlockCellPoint F b c X)))
      (twoBlockRestriction F a (b + 1 + c) π₁ π₂₃ f Z)

variable (ν : AdditiveHaarMeasure F.Carrier)

set_option maxHeartbeats 800000 in
/-- The stable inner integral of the left-associated section is its outer
integrand for the stabilized first inducing form. -/
theorem leftNestedJacquetIntegrand_stabilizes
    (J : TwoBlockInducedCarrier F a b π₁ π₂ →ₗ[ℂ] ℂ)
    (hJ : ∀ v, HasLeviJacquetIntegral a b ψ (pairFunctional ℓ₁ ℓ₂)
      (rectangularMeasure ν (b + 1) (a + 1)) (twoBlockEval F a b π₁ π₂ v) (J v))
    (f : TwoBlockInducedCarrier F (a + 1 + b) c π₁₂ π₃)
    (Y : Mat[c + 1, (a + 1) + (b + 1)]) :
    HasActionStableIntegral Levi[b + 1, a + 1] (rectangularMeasure ν (b + 1) (a + 1))
      (leftNestedJacquetIntegrand.{uF, uV} F (a := a) (b := b) (c := c)
        π₁ π₂ π₃ ψ ℓ₁ ℓ₂ ℓ₃ f Y)
      (jacquetIntegrand (a + 1 + b) c ψ (pairFunctional J ℓ₃)
        (twoBlockEval F (a + 1 + b) c π₁₂ π₃ f) Y) :=
  hasLeviJacquetIntegral_pairTensorContractRight (m := a) (n := b) ψ
    (ev := twoBlockEvalLinear F π₁ π₂) hJ
    ℓ₃ (twoBlockRestriction F (a + 1 + b) c π₁₂ π₃ f Y)
    (intertwiningJacquetKernel (a + 1 + b) c ψ Y)

set_option maxHeartbeats 800000 in
/-- The stable inner integral of the right-associated section is its outer
integrand for the stabilized second inducing form. -/
theorem rightNestedJacquetIntegrand_stabilizes
    (J : TwoBlockInducedCarrier F b c π₂ π₃ →ₗ[ℂ] ℂ)
    (hJ : ∀ v, HasLeviJacquetIntegral b c ψ (pairFunctional ℓ₂ ℓ₃)
      (rectangularMeasure ν (c + 1) (b + 1)) (twoBlockEval F b c π₂ π₃ v) (J v))
    (f : TwoBlockInducedCarrier F a (b + 1 + c) π₁ π₂₃)
    (Z : Mat[(b + 1) + (c + 1), a + 1]) :
    HasActionStableIntegral Levi[c + 1, b + 1] (rectangularMeasure ν (c + 1) (b + 1))
      (rightNestedJacquetIntegrand.{uF, uV} F (a := a) (b := b) (c := c)
        π₁ π₂ π₃ ψ ℓ₁ ℓ₂ ℓ₃ f Z)
      (jacquetIntegrand a (b + 1 + c) ψ (pairFunctional ℓ₁ J)
        (twoBlockEval F a (b + 1 + c) π₁ π₂₃ f) Z) :=
  hasLeviJacquetIntegral_pairTensorContractLeft (m := b) (n := c) ψ
    (ev := twoBlockEvalLinear F π₂ π₃) hJ
    ℓ₁ (twoBlockRestriction F a (b + 1 + c) π₁ π₂₃ f Z)
    (intertwiningJacquetKernel a (b + 1 + c) ψ Z)

end Langlands.Shahidi
