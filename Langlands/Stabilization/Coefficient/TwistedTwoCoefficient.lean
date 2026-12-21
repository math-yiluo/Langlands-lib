import Langlands.Stabilization.Coefficient.TwistedTwoDatum
import Langlands.Stabilization.Coefficient.EvenGLCoefficient

/-! # The two cases of Arthur's twisted coefficient in degree two -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Multiplicative

namespace TwistedTwo

variable {F : Type} [Field F] [NumberField F]

/-- Generator coordinates on the scalar centre of GL₂ and the quadratic torus.
An element outside `U` acts by inversion on the torus character lattice. -/
def Coordinates (U : Subgroup (Gal(AlgebraicClosure F/F)))
    (R : SimpleTwist (Gal(AlgebraicClosure F/F)) 2) (D : EndoscopicDatum R.L 1)
    (A : GlobalData F D) : Prop :=
  A.projection = MonoidHom.id _ ∧ A.G.ρ.ker = ⊤ ∧ A.H.ρ.ker = U ∧
  ∃ (e : ℤ ≃ₗ[ℤ] A.G.M) (f : ℤ ≃ₗ[ℤ] A.H.M),
    (∀ z : center R.L.toMatrixLGroup,
      Doubling.graph R.θ (Matrix.GeneralLinearGroup.scalar (Fin 2) (A.G.eval z (ofAdd (e 1)))) = z.val) ∧
    (∀ z : centreH D, Doubling.graph R.θ (torus (A.H.eval z (ofAdd (f 1)))) = z.val) ∧
    (∀ σ, σ ∉ U → ∀ m, A.H.ρ σ (f m) = f (-m)) ∧
    (∀ m, A.pull (e m) = e (-m)) ∧
    ∃ u : A.G.splitLattice ≃ₗ[ℤ] ℤ, ∀ m, u (A.G.splitMap (e m)) = m

/-- All factors of (3.2.4) in these two cases, with the outer order and value displayed. -/
def Values {R : SimpleTwist (Gal(AlgebraicClosure F/F)) 2} {D : EndoscopicDatum R.L 1}
    (A : GlobalData F D) (o : ℕ) (v : ℚ) : Prop :=
  A.G.kernelOrder = 1 ∧ A.H.kernelOrder = 1 ∧ k A = 1 ∧
  componentOrder (kappaG R.L) = 2 ∧ barredCentreOrder D = 1 ∧ Nat.card D.Out = o ∧
  arthurCoefficient A = v

end TwistedTwo

open TwistedTwo

/-- Arthur (3.2.6) on the two kinds of representatives from §1.2 at `N = 2`. -/
def TwistedTwoCoefficientStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∃ R : SimpleTwist (Gal(AlgebraicClosure F/F)) 2, IsPinnedGL R) ∧
    ∀ R : SimpleTwist (Gal(AlgebraicClosure F/F)) 2, IsPinnedGL R →
      ((∃ A : GlobalData F R.D, EvenGLCoordinates R A) ∧
       ∀ A : GlobalData F R.D, EvenGLCoordinates R A → Values (R := R) A 1 (1/2)) ∧
      ∀ U : Subgroup (Gal(AlgebraicClosure F/F)), U.index = 2 → IsOpen (U : Set (Gal(AlgebraicClosure F/F))) →
        (∃ D : EndoscopicDatum R.L 1, Represents U R D) ∧
        ∀ D : EndoscopicDatum R.L 1, Represents U R D →
          (∃ A : GlobalData F D, Coordinates U R D A) ∧
          ∀ A : GlobalData F D, Coordinates U R D A → Values (R := R) A 2 (1/4)

end Langlands.Stabilization.Coefficient
