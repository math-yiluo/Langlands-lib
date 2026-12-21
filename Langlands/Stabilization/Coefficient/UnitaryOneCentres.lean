import Langlands.Stabilization.Coefficient.UnitaryOneDatum

/-! # The fixed centres and the two character modules for unitary base change -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter Multiplicative

/-- Characters given by the two diagonal entries and the first entry, respectively. -/
def UnitaryOneCoordinates {F : Type} [Field F] [NumberField F]
    (E : IntermediateField F (AlgebraicClosure F)) (R : SimpleTwist (Gal(AlgebraicClosure F/F)) 2)
    (A : GlobalData F R.D) : Prop :=
  A.projection = MonoidHom.id _ ∧ A.G.ρ.ker = E.fixingSubgroup ∧ A.H.ρ.ker = E.fixingSubgroup ∧
  ∃ (e : (ℤ × ℤ) ≃ₗ[ℤ] A.G.M) (f : ℤ ≃ₗ[ℤ] A.H.M),
    (∀ z : center R.L.toMatrixLGroup,
      (A.G.eval z (ofAdd (e (1,0))) : ℂ) = z.val.val (0 : Fin 4) (0 : Fin 4) ∧
      (A.G.eval z (ofAdd (e (0,1))) : ℂ) = z.val.val (1 : Fin 4) (1 : Fin 4)) ∧
    (∀ z : centreH R.D, (A.H.eval z (ofAdd (f 1)) : ℂ) = z.val.val (0 : Fin 4) (0 : Fin 4)) ∧
    (∀ σ : Gal(AlgebraicClosure F/F), σ ∉ E.fixingSubgroup →
      (∀ m n, A.G.ρ σ (e (m,n)) = e (n,m)) ∧ A.H.ρ σ (f 1) = -f 1) ∧
    (∀ m n, A.pull (e (m,n)) = e (-n,-m)) ∧
    ∃ u : A.G.splitLattice ≃ₗ[ℤ] ℤ, ∀ m n, u (A.G.splitMap (e (m,n))) = m + n

/-- Geometry, fixed matrices and existence of the global centres with their actions. -/
def UnitaryOneCentresStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (E : IntermediateField F (AlgebraicClosure F)),
    Module.finrank F E = 2 →
    ∀ R : SimpleTwist (Gal(AlgebraicClosure F/F)) 2, IsUnitaryOne E R →
      SimpleGeometry R ∧ center R.L.toMatrixLGroup = R.L.dual ∧ centreH R.D = R.D.dual ∧
      (∀ z, z ∈ fixedG R.L ↔ ∃ x, z = Doubling.graph R.θ (unitaryPair x x)) ∧
      (∀ z, z ∈ fixedH R.D ↔ z = 1 ∨ z = Doubling.graph R.θ (unitaryPair (-1) (-1))) ∧
      ∃ A : GlobalData F R.D, UnitaryOneCoordinates E R A

end Langlands.Stabilization.Coefficient
