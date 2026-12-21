import Langlands.Stabilization.Coefficient.EvenGLDatum
import Mathlib.Data.ZMod.Basic

/-! # Character coordinates on the scalar centre and the signs -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Matrix Multiplicative

/-- Evaluation at the standard generator gives the scalar itself on either centre. -/
def EvenGLCoordinates {F : Type} [Field F] [NumberField F] {n : ℕ}
    (R : SimpleTwist (Gal(AlgebraicClosure F/F)) n) (A : GlobalData F R.D) : Prop :=
  A.projection = MonoidHom.id _ ∧ A.G.ρ.ker = ⊤ ∧ A.H.ρ.ker = ⊤ ∧
  ∃ (e : ℤ ≃ₗ[ℤ] A.G.M) (f : ZMod 2 ≃ₗ[ℤ] A.H.M),
    (∀ z : center R.L.toMatrixLGroup,
      Doubling.graph R.θ (GeneralLinearGroup.scalar (Fin n) (A.G.eval z (ofAdd (e 1)))) = z.val) ∧
    (∀ z : centreH R.D,
      Doubling.graph R.θ (GeneralLinearGroup.scalar (Fin n) (A.H.eval z (ofAdd (f 1)))) = z.val) ∧
    (∀ m, A.pull (e m) = e (-m)) ∧
    ∃ u : A.G.splitLattice ≃ₗ[ℤ] ℤ, ∀ m, u (A.G.splitMap (e m)) = m

/-- Existence of the global data with the split scalar and sign characters. -/
def EvenGLCentresStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → Even n →
    ∀ R : SimpleTwist (Gal(AlgebraicClosure F/F)) n, IsPinnedGL R →
      ∃ A : GlobalData F R.D, EvenGLCoordinates R A

end Langlands.Stabilization.Coefficient
