import Langlands.Ngo.ToralGenerators

/-! # The Jacobian of the toral quotient and changes of basic invariants -/

set_option autoImplicit false

universe u v w z

namespace Langlands.Ngo

/-- Change of generators respects the degrees and has constant invertible Jacobian. -/
def ToralGeneratorChangeStatement : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type v) (X : Type w) (Y : Type z)
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : RootDatum ι X Y) (F G : ToralGenerators k P),
    (∀ i, MvPolynomial.IsWeightedHomogeneous F.degree (F.change G (MvPolynomial.X i)) (G.degree i)) ∧
    ∃ c : kˣ, polynomialJacobian (fun i => F.change G (MvPolynomial.X i)) = MvPolynomial.C (c : k)

/-- The square of the Jacobian is the pullback of Ngô's discriminant up to a nonzero scalar. -/
def ToralJacobianStatement : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type v) [Finite ι] (X : Type w) (Y : Type z)
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b → ∀ (F : ToralGenerators k P)
      (B : Module.Basis (Fin (Module.finrank ℤ X)) ℤ X),
      ∃ c : kˣ, F.jacobian B ^ 2 =
        MvPolynomial.C (c : k) * toralCoordinates k B (rootDiscriminant k P).val

end Langlands.Ngo
