import Langlands.Endoscopy.SU21.Coefficient
import Langlands.Endoscopy.SU21.QuadraticConstant
import Langlands.LocalField.PadicTowerModuleTopology

/-! # The nonsplit local coefficient under restriction of scalars -/

noncomputable section

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.NonabelianSystem Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.SU21

universe u v

/-- The product of the absolute simple lifts for the opposite signs of both
root vectors gives the same representative of the relative reflection. -/
theorem w_negative_pinned (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] :
    ((w F E).val : Matrix (Fin 3) (Fin 3) E) =
      !![0, -1, 0; 1, 0, 0; 0, 0, 1] * !![1, 0, 0; 0, 0, -1; 0, 1, 0] *
        !![0, -1, 0; 1, 0, 0; 0, 0, 1] := by
  rw [w_pinned]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

section

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (e : ReciprocityFamily K) (ε : Assignment.{u,u} K)
  (A F E : Extension K) (i : A.field ≤ F.field) (h : F.field ≤ E.field)

/-- Contribution of a multipliable rank-one root to the Weyl lambda factor. -/
def weylLambda (ψ : AdditiveCharacter K A) (da : HaarMeasure K A)
    (dx : HaarMeasure K F) (dz : HaarMeasure K E) : ℂ :=
  towerLambda K e ε A E (i.trans h) ψ da dz ^ 2 / towerLambda K e ε A F i ψ da dx

/-- Gamma product over the smaller field, with the two monomial factors of
weights one and two, respectively. -/
def inducedProduct (ψ : AdditiveCharacter K A) (da : HaarMeasure K A)
    (κ : FieldCharacter K E) (ρ : FieldCharacter K F) (s : ℂ) : ℂ :=
  inducedGamma K e ε A E (i.trans h) ψ da κ s * inducedGamma K e ε A F i ψ da ρ (2 * s)

end

/-- With the original Whittaker datum, either consistent sign of the additive
character in the factors gives the local coefficient. In each case the
coefficient equation forces the corresponding Weyl constant. -/
def NormalizationStatement {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) : Prop :=
  ∀ (e : ReciprocityFamily K) (ε : Assignment.{u,u} K), IsSystem K e ε →
    ∀ (A F E : Extension K) (i : A.field ≤ F.field) (h : F.field ≤ E.field),
      letI : Algebra (Padic p) F.field := (F.asPadicField (p := p)).algebra
      letI : Algebra (Padic p) E.field := (E.asPadicField (p := p)).algebra
      letI : Algebra F.field E.field := (IntermediateField.inclusion h).toAlgebra
      letI : IsScalarTower (Padic p) F.field E.field := IsScalarTower.of_algebraMap_eq' rfl
      letI := (fieldData K A).topology
      letI := (fieldData K A).valuativeRel
      letI := (fieldData K A).localField
      letI := (fieldData K F).topology
      letI := (fieldData K F).valuativeRel
      letI := (fieldData K F).localField
      letI := (fieldData K E).topology
      letI := (fieldData K E).valuativeRel
      letI := (fieldData K E).localField
      let c₀ := fun H : PadicField.{u} p => Algebra.charZero_of_charZero (Padic p) H.Carrier
      letI : CharZero F.field := c₀ (F.asPadicField (p := p))
      letI : CharZero E.field := c₀ (E.asPadicField (p := p))
      letI : IsModuleTopology F.field E.field :=
        PadicField.padicTowerModuleTopology p (F.asPadicField (p := p)) (E.asPadicField (p := p))
      letI := LocalFieldTopology.totallyDisconnectedSpace F.field
      letI := LocalFieldTopology.totallyDisconnectedSpace E.field
      letI := borel F.field
      letI := borel E.field
      letI : BorelSpace F.field := ⟨rfl⟩
      letI : BorelSpace E.field := ⟨rfl⟩
      ∀ [Algebra.IsQuadraticExtension F.field E.field] (ψ : AdditiveCharacter K A)
        (da : HaarMeasure K A) (dx : HaarMeasure K F)
        (dy : AdditiveHaarMeasure (TraceZero F.field E.field)) (dz : HaarMeasure K E),
        let ψF := traceCharacter K A F i ψ
        let ψE := traceCharacter K F E h ψF
        SelfDualOn K A ψ da → SelfDualOn K F ψF dx → LineSelfDual ψF dy → SelfDualOn K E ψE dz →
        ∀ (χ : FieldCharacter K E) (μ : ContinuousMonoidHom (normOne F.field E.field) ℂˣ)
          (η : FieldCharacter K F),
          (∀ a, ‖(χ a : ℂ)‖ = 1) → (∀ a, ‖(μ a : ℂ)‖ = 1) → IsNormSign E.field η →
          let ξ := restrictChar F.field χ
          let κ := inducingChar χ μ
          let C := coefficientFactor (fieldData K F) (fieldData K E) ψF dx dz η ξ κ
          let W := fun φ => weylLambda K e ε A F E i h φ da dx dz
          let P := fun φ => inducedProduct K e ε A F E i h φ da κ (ξ * η)
          let ψ' := ψ.scale (-1)
          let holds := IsLocalCoefficient ψE dz dy χ μ
          holds C ∧
          (∀ φ, φ = ψ ∨ φ = ψ' →
            W φ ≠ 0 ∧ (∀ s, (W φ)⁻¹ * P φ s = C s) ∧
            ∀ L : ℂ, holds (fun s => L⁻¹ * P φ s) ↔ L = W φ) ∧
          (∀ s, (W ψ)⁻¹ * P ψ' s = W ψ' / W ψ * C s) ∧
          (letI : Algebra A.field F.field := (IntermediateField.inclusion i).toAlgebra
           ∀ [Algebra.IsQuadraticExtension A.field F.field] (ν : FieldCharacter K A),
             IsNormSign F.field ν → W ψ' / W ψ = (ν (-1) : ℂ))

end Langlands.Endoscopy.SU21
