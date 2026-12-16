import Langlands.Ngo.GoodCharacteristic
import Langlands.Ngo.ToralQuotient
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Homogeneous generators and the coordinate Jacobian of the toral quotient -/

set_option autoImplicit false
noncomputable section

universe u v w z

namespace Langlands.Ngo

section

variable (k : Type u) [Field k] {X : Type w} [AddCommGroup X]

/-- Send the linear functions attached to a lattice basis to the polynomial variables. -/
def toralCoordinates {σ : Type*} (B : Module.Basis σ ℤ X) :
    toralAlgebra k X ≃ₐ[k] MvPolynomial σ k :=
  SymmetricAlgebra.equivMvPolynomial (B.baseChange k)

@[simp] theorem toralCoordinates_linear {σ : Type*} (B : Module.Basis σ ℤ X) (i : σ) :
    toralCoordinates k B (toralLinear k (B i)) = MvPolynomial.X i := by
  simpa only [Module.Basis.baseChange_apply, toralCoordinates, toralLinear] using
    SymmetricAlgebra.equivMvPolynomial_ι_apply (B.baseChange k) i

variable {ι : Type v} {Y : Type z} [AddCommGroup Y]

/-- A polynomial presentation by homogeneous basic invariants on the full torus.
The degrees refer to ordinary total degree on the covering space. -/
structure ToralGenerators [Module.Free ℤ X] [Module.Finite ℤ X] (P : RootDatum ι X Y) where
  equiv : MvPolynomial (Fin (Module.finrank ℤ X)) k ≃ₐ[k] toralInvariants k P
  degree : Fin (Module.finrank ℤ X) → ℕ
  positive : ∀ i, 0 < degree i
  homogeneous : ∀ (B : Module.Basis (Fin (Module.finrank ℤ X)) ℤ X) i,
    MvPolynomial.IsHomogeneous (toralCoordinates k B (equiv (MvPolynomial.X i)).val) (degree i)

variable {k} [Module.Free ℤ X] [Module.Finite ℤ X] {P : RootDatum ι X Y} (F : ToralGenerators k P)

/-- Express the basic invariants in the coordinates associated to `B`. -/
def ToralGenerators.polynomial (B : Module.Basis (Fin (Module.finrank ℤ X)) ℤ X)
    (i : Fin (Module.finrank ℤ X)) : MvPolynomial (Fin (Module.finrank ℤ X)) k :=
  toralCoordinates k B (F.equiv (MvPolynomial.X i)).val

/-- Determinant of the matrix whose row `i` is the gradient of `f i`. -/
def polynomialJacobian {n : ℕ} (f : Fin n → MvPolynomial (Fin n) k) : MvPolynomial (Fin n) k :=
  Matrix.det (Matrix.of fun i j => MvPolynomial.pderiv j (f i))

/-- Jacobian of the quotient in coordinates on the source and target. -/
def ToralGenerators.jacobian (B : Module.Basis (Fin (Module.finrank ℤ X)) ℤ X) :
    MvPolynomial (Fin (Module.finrank ℤ X)) k :=
  polynomialJacobian (F.polynomial B)

/-- Write the `G` generators as polynomials in the `F` generators. -/
def ToralGenerators.change (G : ToralGenerators k P) :
    MvPolynomial (Fin (Module.finrank ℤ X)) k ≃ₐ[k] MvPolynomial (Fin (Module.finrank ℤ X)) k :=
  G.equiv.trans F.equiv.symm

@[simp] theorem ToralGenerators.equiv_change (G : ToralGenerators k P)
    (p : MvPolynomial (Fin (Module.finrank ℤ X)) k) : F.equiv (F.change G p) = G.equiv p :=
  F.equiv.apply_symm_apply _

end

/-- A full set of homogeneous polynomial generators exists under the height bound. -/
def ToralPolynomialityStatement : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type v) [Finite ι] (X : Type w) (Y : Type z)
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b → Nonempty (ToralGenerators k P)

end Langlands.Ngo
