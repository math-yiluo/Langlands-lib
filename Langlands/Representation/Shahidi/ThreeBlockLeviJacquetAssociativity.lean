import Langlands.Representation.Shahidi.JacquetThreeBlockRegrouping
import Langlands.Representation.Shahidi.NestedLeviJacquetComparison

/-!
# Induction in stages for Levi-stabilized Jacquet functionals

The bracketings give the same scalar cell evaluations with the same
character kernel under the three-block change of coordinates.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
private local instance : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
private local instance : SecondCountableTopology F.Carrier :=
  F.canonicalTopologicalData.secondCountableTopology
private local instance : MeasurableSpace F.Carrier := borel _
private local instance : BorelSpace F.Carrier := ⟨rfl⟩

variable {V₁ V₂ V₃ : Type (max uF uV)}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup V₃] [Module ℂ V₃]
variable (π₁ : Representation ℂ (GeneralLinear (a + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (b + 1) F.Carrier) V₂)
  (π₃ : Representation ℂ (GeneralLinear (c + 1) F.Carrier) V₃)
  (h₁ : IsSmooth π₁) (h₂ : IsSmooth π₂) (h₃ : IsSmooth π₃)

local notation "π₁₂" => twoBlockInduced F a b π₁ π₂
local notation "π₂₃" => twoBlockInduced F b c π₂ π₃
local notation "πL" => twoBlockInduced F (a + 1 + b) c π₁₂ π₃
local notation "πR" => twoBlockInduced F a (b + 1 + c) π₁ π₂₃
local notation "rL" => a + 1 + b + 1 + c
local notation "rR" => a + 1 + (b + 1 + c)

private abbrev totalRankAssoc (a b c : ℕ) :
    (a + 1 + b + 1 + c) + 1 = (a + 1 + (b + 1 + c)) + 1 :=
  Nat.add_assoc (a + 1) (b + 1) (c + 1)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- The explicit ordered regrouping on the two actual nested inductions. -/
def leviJacquetRegrouping :
    Representation.Equiv πL ((πR).comp
      (GeneralLinear.reindex (R := F.Carrier) (finCongr (totalRankAssoc a b c))).toMonoidHom) := by
  have E := threeBlockJacquetRegrouping.{uF, uV} F F.canonicalTopologicalData
    (a := a) (b := b) (c := c) (SmoothRep.of π₁ h₁) (SmoothRep.of π₂ h₂) (SmoothRep.of π₃ h₃)
  dsimp +instances only [SmoothRep.of, SmoothRep.representation, Rep.of,
    SmoothRep.instAddCommGroupVObjRepSmoothRepProperty, SmoothRep.instModuleVObjRepSmoothRepProperty,
    twoBlockInduced, PadicField.canonicalNormalizedProductInduced, twoBlockShape,
    totalRankAssoc, Nat.succ_eq_add_one] at E ⊢
  exact E

variable (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)
  (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (ℓ₃ : V₃ →ₗ[ℂ] ℂ)

section CellScalar

attribute [local irreducible] threeBlockJacquetRegrouping

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 2500 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem leviJacquetRegrouping_cellScalar
    (f : TwoBlockInducedCarrier F (a + 1 + b) c π₁₂ π₃)
    (Y : Matrix (Fin (c + 1)) (Fin ((a + 1) + (b + 1))) F.Carrier)
    (Z : Matrix (Fin (b + 1)) (Fin (a + 1)) F.Carrier) :
    let xz := threeBlockJacquetChange (Y, Z)
    pairFunctional ((pairFunctional ℓ₁ ℓ₂).comp
        (twoBlockEvalLinear F π₁ π₂ (twoBlockCellPoint F a b Z))) ℓ₃
        (twoBlockRestriction F (a + 1 + b) c π₁₂ π₃ f Y) =
      pairFunctional ℓ₁ ((pairFunctional ℓ₂ ℓ₃).comp
          (twoBlockEvalLinear F π₂ π₃ (twoBlockCellPoint F b c xz.1)))
        (twoBlockRestriction F a (b + 1 + c) π₁ π₂₃
          (leviJacquetRegrouping.{uF, uV} F π₁ π₂ π₃ h₁ h₂ h₃ f) xz.2) := by
  let xz := threeBlockJacquetChange (Y, Z)
  let T := F.canonicalTopologicalData
  let A := SmoothRep.of π₁ h₁
  let B := SmoothRep.of π₂ h₂
  let C := SmoothRep.of π₃ h₃
  have hZ := determinantNorm_twoBlockCellPoint F Z
  have hX := determinantNorm_twoBlockCellPoint F xz.1
  have eval := threeBlockJacquetRegrouping_scalar.{uF, uV} F T (a := a) (b := b) (c := c) A B C ℓ₁ ℓ₂ ℓ₃
  dsimp +instances only [T, A, B, C, SmoothRep.of, SmoothRep.representation, Rep.of,
    SmoothRep.instAddCommGroupVObjRepSmoothRepProperty, SmoothRep.instModuleVObjRepSmoothRepProperty,
    TwoBlockInducedCarrier, twoBlockInducingRepresentation, twoBlockParabolic,
    twoBlockInduced, PadicField.canonicalNormalizedProductInduced, twoBlockShape,
    Nat.succ_eq_add_one] at eval f
  have hscalar := eval f Y Z hZ hX
  dsimp +instances only [twoBlockRestriction, twoBlockEvalLinear, twoBlockEval,
    leviJacquetRegrouping, SmoothRep.of, SmoothRep.representation,
    Rep.of, SmoothRep.instAddCommGroupVObjRepSmoothRepProperty, SmoothRep.instModuleVObjRepSmoothRepProperty,
    twoBlockInduced, PadicField.canonicalNormalizedProductInduced, twoBlockInducingRepresentation,
    twoBlockParabolic, twoBlockShape, Nat.succ_eq_add_one] at hscalar ⊢
  convert hscalar using 2 <;> rfl

end CellScalar

set_option maxHeartbeats 1200000 in
/-- The two Levi-stabilized scalar integrands agree after the shear. -/
theorem leviJacquetRegrouping_integrands
    (f : TwoBlockInducedCarrier F (a + 1 + b) c π₁₂ π₃)
    (Y : Matrix (Fin (c + 1)) (Fin ((a + 1) + (b + 1))) F.Carrier)
    (Z : Matrix (Fin (b + 1)) (Fin (a + 1)) F.Carrier) :
    let xz := threeBlockJacquetChange (Y, Z)
    leftNestedJacquetIntegrand.{uF, uV} F π₁ π₂ π₃ ψ ℓ₁ ℓ₂ ℓ₃ f Y Z =
      rightNestedJacquetIntegrand.{uF, uV} F π₁ π₂ π₃ ψ ℓ₁ ℓ₂ ℓ₃
        (leviJacquetRegrouping.{uF, uV} F π₁ π₂ π₃ h₁ h₂ h₃ f) xz.2 xz.1 := by
  let xz := threeBlockJacquetChange (Y, Z)
  have hkernel := (threeBlockJacquetChange_kernels ψ Y Z).trans
    (mul_comm (intertwiningJacquetKernel b c ψ xz.1) (intertwiningJacquetKernel a (b + 1 + c) ψ xz.2))
  have hscalar := leviJacquetRegrouping_cellScalar.{uF, uV} F π₁ π₂ π₃ h₁ h₂ h₃ ℓ₁ ℓ₂ ℓ₃ f Y Z
  exact congrArg₂ (fun x y : ℂ => x * y) hkernel hscalar

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- With rectangular measures from the same field Haar measure, the
normalized nested Levi Jacquet functionals coincide under ordered regrouping. -/
theorem nestedLeviJacquetFunctional_eq
    (hπ₁ : IsOfWhittakerType a (standardCharacter ψ a) π₁)
    (hπ₂ : IsOfWhittakerType b (standardCharacter ψ b) π₂)
    (hπ₃ : IsOfWhittakerType c (standardCharacter ψ c) π₃)
    (hℓ₁ : ℓ₁ ≠ 0) (hℓ₂ : ℓ₂ ≠ 0) (hℓ₃ : ℓ₃ ≠ 0)
    (J₁₂ : TwoBlockInducedCarrier F a b π₁ π₂ →ₗ[ℂ] ℂ)
    (J₂₃ : TwoBlockInducedCarrier F b c π₂ π₃ →ₗ[ℂ] ℂ)
    (JL : glFunctionals ψ rL πL) (JR : glFunctionals ψ rR πR)
    (h₁₂ : ∀ f, HasLeviJacquetIntegral a b ψ (pairFunctional ℓ₁ ℓ₂)
      (rectangularMeasure ν (b + 1) (a + 1)) (twoBlockEval F a b π₁ π₂ f) (J₁₂ f))
    (h₂₃ : ∀ f, HasLeviJacquetIntegral b c ψ (pairFunctional ℓ₂ ℓ₃)
      (rectangularMeasure ν (c + 1) (b + 1)) (twoBlockEval F b c π₂ π₃ f) (J₂₃ f))
    (hL : ∀ f, HasLeviJacquetIntegral (a + 1 + b) c ψ (pairFunctional J₁₂ ℓ₃)
      (rectangularMeasure ν (c + 1) ((a + 1) + (b + 1)))
      (twoBlockEval F (a + 1 + b) c π₁₂ π₃ f) (JL.val f))
    (hR : ∀ f, HasLeviJacquetIntegral a (b + 1 + c) ψ (pairFunctional ℓ₁ J₂₃)
      (rectangularMeasure ν ((b + 1) + (c + 1)) (a + 1))
      (twoBlockEval F a (b + 1 + c) π₁ π₂₃ f) (JR.val f)) :
    JL.val = JR.val.comp (leviJacquetRegrouping.{uF, uV} F π₁ π₂ π₃
      hπ₁.1.1 hπ₂.1.1 hπ₃.1.1).toLinearEquiv.toLinearMap :=
  nestedLeviJacquetFunctional_eq_of_integrands.{uF, uV} F π₁ π₂ π₃ ψ ν ℓ₁ ℓ₂ ℓ₃
    hπ₁ hπ₂ hπ₃ hℓ₁ hℓ₂ hℓ₃ J₁₂ J₂₃ JL JR h₁₂ h₂₃ hL hR
    (leviJacquetRegrouping.{uF, uV} F π₁ π₂ π₃ hπ₁.1.1 hπ₂.1.1 hπ₃.1.1)
    (leviJacquetRegrouping_integrands.{uF, uV} F π₁ π₂ π₃ hπ₁.1.1 hπ₂.1.1 hπ₃.1.1 ψ ℓ₁ ℓ₂ ℓ₃)

end Langlands.Shahidi
