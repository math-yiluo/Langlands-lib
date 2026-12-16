import Langlands.Ngo.ToralDifferential

/-! # Discriminant divisibility for invariant polynomial one-forms -/

set_option autoImplicit false
noncomputable section

universe u v w z

namespace Langlands.Ngo

/-- The coefficient matrix of a family of forms in a lattice basis, one form per row. -/
def toralFormRows (k : Type u) [Field k] {X : Type w} [AddCommGroup X]
    {n : ℕ} (L : Module.Basis (Fin n) ℤ X) {A : Type*} [CommRing A] [Algebra k A]
    (ω : Fin n → toralForms k X A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => ((L.baseChange k).baseChange A).repr (ω i) j

/-- The square of every invariant row determinant is divisible by the product of all roots. -/
def ToralFormDiscriminantStatement : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type v) [Finite ι] (X : Type w) (Y : Type z)
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b → ∀ (n : ℕ) (L : Module.Basis (Fin n) ℤ X)
      (ω : Fin n → toralForms k X (toralAlgebra k X)), (∀ i, ω i ∈ toralInvariantForms k P) →
      (rootDiscriminant k P).val ∣ (toralFormRows k L ω).det ^ 2

end Langlands.Ngo
