import Langlands.Stabilization.Descent.DescentRank
import Langlands.LinearAlgebra.FiniteCartanClassificationStatement

/-! # Nontrivial returns on a simple absolute diagram -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open DescentRank

namespace DescentGeometry

/-- The ordered Cartan matrix in some numbering of the simple roots. -/
abbrev Diagram {Ix : Type} (C : Ix → Ix → ℤ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  Langlands.LinearAlgebra.FiniteCartanMatrix.HasCartanMatrix (Matrix.of C) M

/-- The order refers to the first return on one factor. -/
def HasShape {Ix : Type} (C : Ix → Ix → ℤ) (order : ℕ) (H : Shape) : Prop :=
  match H with
  | .evenA m => 1 ≤ m ∧ Diagram C (CartanMatrix.A (2*m)) ∧ order = 2
  | .oddA m => 2 ≤ m ∧ Diagram C (CartanMatrix.A (2*m-1)) ∧ order = 2
  | .orthogonal m => 4 ≤ m ∧ Diagram C (CartanMatrix.D m) ∧ order = 2
  | .exceptional => Diagram C (CartanMatrix.E 6) ∧ order = 2
  | .triality => Diagram C (CartanMatrix.D 4) ∧ order = 3

end DescentGeometry

open DescentGeometry

/-- Shape and adjoint dimension of a simple factor with a nonidentity
permutation of the base preserving the ordered Cartan integers. -/
def DescentShapeStatement : Prop :=
  ∀ {J X Y : Type} [Finite J] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (Q : RootDatum J X Y) [Q.IsReduced]
    (b : Q.Base) (δ : Equiv.Perm b.support),
    (∀ i j : J, Relation.ReflTransGen (fun r s => Q.pairing r s ≠ 0) i j) →
    δ ≠ 1 → (∀ i j, Q.pairing (δ i).val (δ j).val = Q.pairing i.val j.val) →
    ∃ H : Shape, HasShape (fun i j : b.support => Q.pairing i.val j.val) (orderOf δ) H ∧
      Nat.card J + Nat.card b.support = H.dim

end Langlands.Stabilization.Descent
