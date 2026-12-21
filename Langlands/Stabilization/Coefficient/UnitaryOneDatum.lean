import Langlands.Stabilization.Coefficient.SimpleTwist
import Mathlib.FieldTheory.Galois.Infinite

/-! # Standard base change for the one-dimensional unitary group -/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter Matrix
open scoped Classical

/-- The two dual coordinates of the restriction of scalars. -/
def unitaryPair (x y : ℂˣ) : ComplexGL 2 :=
  Doubling.pair (GeneralLinearGroup.scalar (Fin 1) x, GeneralLinearGroup.scalar (Fin 1) y)

variable {F : Type} [Field F]

/-- The permutation action on the two factors. -/
def unitaryLift (E : IntermediateField F (AlgebraicClosure F)) (σ : Gal(AlgebraicClosure F/F)) :
    ComplexGL 2 := if σ ∈ E.fixingSubgroup then 1 else Doubling.swap 1

/-- The dual extension and the conjugate inverse transpose of the restriction of scalars. -/
def IsUnitaryOne (E : IntermediateField F (AlgebraicClosure F))
    (R : SimpleTwist (Gal(AlgebraicClosure F/F)) 2) : Prop :=
  (∀ g σ, (g, σ) ∈ R.base ↔ ∃ x y, g = unitaryPair x y * unitaryLift E σ) ∧
    ∀ g, (R.θ g).val = (Doubling.swap 1).val * (g⁻¹).valᵀ * (Doubling.swap 1).val

/-- Existence and the standard base change embedding, including the Galois lifts. -/
def UnitaryOneDatumStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (E : IntermediateField F (AlgebraicClosure F)),
    Module.finrank F E = 2 →
    (∃ R : SimpleTwist (Gal(AlgebraicClosure F/F)) 2, IsUnitaryOne E R) ∧
    ∀ R : SimpleTwist (Gal(AlgebraicClosure F/F)) 2, IsUnitaryOne E R →
      (∀ x y, R.θ (unitaryPair x y) = unitaryPair y⁻¹ x⁻¹) ∧
      (∀ σ, R.θ (unitaryLift E σ) = unitaryLift E σ) ∧
      ∀ g σ, (g, σ) ∈ R.D.group ↔
        ∃ x, g = Doubling.graph R.θ (unitaryPair x x⁻¹ * unitaryLift E σ)

end Langlands.Stabilization.Coefficient
