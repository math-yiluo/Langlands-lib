import Langlands.Stabilization.Coefficient.UnitaryOneCentres

/-! # Coefficients for standard base change from the unitary torus -/

namespace Langlands.Stabilization.Coefficient

/-- For every quadratic extension there is a realization, and all such realizations
have the simple twisted coefficient in each of the three normalizations. -/
def UnitaryOneCoefficientStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (E : IntermediateField F (AlgebraicClosure F)),
    Module.finrank F E = 2 →
    (∃ (R : SimpleTwist (Gal(AlgebraicClosure F/F)) 2) (A : GlobalData F R.D),
      IsUnitaryOne E R ∧ UnitaryOneCoordinates E R A) ∧
    ∀ R : SimpleTwist (Gal(AlgebraicClosure F/F)) 2, IsUnitaryOne E R →
      ∀ A : GlobalData F R.D, UnitaryOneCoordinates E R A → SimpleValues R A

end Langlands.Stabilization.Coefficient
