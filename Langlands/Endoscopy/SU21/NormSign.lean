import Langlands.ClassFieldTheory.Local.Norms
import Langlands.Endoscopy.TateStrip
import Langlands.HarmonicAnalysis.CharacterTransport

/-! # The quadratic character and the normalization of the induction constant -/

noncomputable section

open Langlands.HarmonicAnalysis Langlands.LocalClassField Langlands.LocalFactor.PadicAbelian

namespace Langlands.Endoscopy.SU21

universe u v

/-- The nontrivial sign on the base units with kernel the actual norm subgroup. -/
def IsNormSign {F : Type u} (E : Type v) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [TopologicalSpace F] (η : Quasicharacter F) : Prop :=
  η ≠ 1 ∧ (∀ a, (η a) ^ 2 = 1) ∧ ∀ a, η a = 1 ↔ a ∈ normSubgroup F E

/-- For the character associated to a quadratic field extension, its central
local constant in the self-dual measure convention. -/
def quadraticLambda {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (TF : F.TopologicalData)
    (η : @Quasicharacter F.Carrier _ TF.topology)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ TF.topology)
    (dx : @AdditiveHaarMeasure F.Carrier _ TF.topology (@borel F.Carrier TF.topology)) : ℂ :=
  letI := TF.topology
  letI := borel F.Carrier
  epsilon TF η ψ dx.measure (1 / 2)

/-- The quadratic character exists uniquely. The induction constant is nonzero,
and its dependence on the sign of the additive character is explicit. -/
def NormSignStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] : Prop :=
  letI := TF.topology
  letI := TE.topology
  letI := TF.valuativeRel
  letI := TE.valuativeRel
  letI := TF.localField
  letI := TE.localField
  letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  letI : CharZero E.Carrier := Algebra.charZero_of_charZero (Padic p) E.Carrier
  letI : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  letI := LocalFieldTopology.totallyDisconnectedSpace E.Carrier
  letI := borel F.Carrier
  letI := borel E.Carrier
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  letI : BorelSpace E.Carrier := ⟨rfl⟩
  ∀ [IsModuleTopology F.Carrier E.Carrier],
    (∃! η : Quasicharacter F.Carrier, IsNormSign E.Carrier η) ∧
    ∀ (η : Quasicharacter F.Carrier), IsNormSign E.Carrier η →
      (∀ a, ‖(η a : ℂ)‖ = 1) ∧
      ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (dx : AdditiveHaarMeasure F.Carrier),
        IsSelfDual ψ dx →
        quadraticLambda TF η ψ dx ≠ 0 ∧
        quadraticLambda TF η ψ dx ^ 2 = (η (-1) : ℂ) ∧
        quadraticLambda TF η (ψ.scale (-1)) dx = (η (-1) : ℂ) * quadraticLambda TF η ψ dx

end Langlands.Endoscopy.SU21
