import Langlands.Ngo.Local.CameralArc
import Langlands.Ngo.ToralGenerators
import Langlands.Algebra.RootValuation.TwistedJacobian
import Mathlib.LinearAlgebra.Dual.Basis

/-! # Root differentials and polynomial coordinates on the split Cartan -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation
open scoped TensorProduct

variable (k : Type*) [Field k] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Evaluate a tangent vector on the character given by a root. -/
def rootForm (P : RootDatum ι X Y) (i : ι) : Local.toralLie k X →ₗ[k] k :=
  Dual.eval k (k ⊗[ℤ] X) (1 ⊗ₜ[ℤ] P.root i)

/-- Dual to the scalar extension of the chosen character basis. -/
def cartanBasis {n : ℕ} (B : Basis (Fin n) ℤ X) : Basis (Fin n) k (Local.toralLie k X) :=
  (B.baseChange k).dualBasis

/-- The action on the split Lie algebra has an integral matrix of the required
period. Its rank defect agrees with the conductor of the generator. -/
def CartanActionStatement : Prop :=
  ∀ (k ι X Y : Type*) [Field k] [AddCommGroup X] [AddCommGroup Y]
    (P : RootDatum ι X Y) (n : ℕ) (B : Basis (Fin n) ℤ X) (w : P.weylGroup),
    let W := Local.lieAction k P w
    conductor W = Local.generatorConductor (Local.lieAction k P) w ∧
    (∃ M : Matrix (Fin n) (Fin n) ℤ, M ^ orderOf w = 1 ∧
      LinearMap.toMatrix (cartanBasis k B) (cartanBasis k B) W.toLinearMap =
        M.map (Int.castRingHom k)) ∧
    ∀ (v : Local.toralLie k X) (i : ι),
      rootForm k P i (W v) = rootForm k P (P.weylGroupToPerm w⁻¹ i) v

/-- The basic invariants are fixed by the Weyl action in these coordinates,
and the discriminant and the split Jacobian square are products of root forms
up to the scalar in the Jacobian formula. -/
def CartanCoordinatesStatement : Prop :=
  ∀ (k ι X Y : Type*) [Field k] [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base), GoodCharacteristic k b →
    ∀ (F : ToralGenerators k P) (B : Basis (Fin (finrank ℤ X)) ℤ X),
      let T := cartanBasis k B
      let D := ∏ i, formPolynomial T (rootForm k P i)
      (∀ w, InvariantInBasis T (Local.lieAction k P w) (F.polynomial B)) ∧
      toralCoordinates k B (rootDiscriminant k P).val = D ∧
      ∃ c : kˣ, (AffineJet.jacobian (F.polynomial B)).det ^ 2 = MvPolynomial.C (c : k) * D

end Langlands.Ngo.DeltaCodimension
