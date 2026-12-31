import Langlands.Stabilization.Descent.DescentRationalXi

/-! # Transport of fixed geometric components on a stable parameter -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients TwistedElliptic DescentRationalXi

namespace DescentStableXi

/-- The full twisted centralizer included in the ambient geometric points. -/
def into {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    (a : A.Point) : Geom (Input.fullGroup (A := A) a) →* Geom A.G :=
  GaloisH1.onPoints (Centralizer.full A.X.group.reductive A.X.twist a.val).hom

end DescentStableXi

open DescentStableXi

/-- The order used in descent is independent of the rational representative.
The product of the arithmetic factors enjoys the same invariance. -/
def DescentStableXiStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
      (a b : A.Point) (x : Geom A.G),
    endpoint A.X.twist a.val x = geometricPoint b.val →
    IsStableTransporter A.X.group.reductive A.X.twist a.val x →
    ∃ e : Input.FixedXi (A := A) b ≃ Input.FixedXi (A := A) a,
      ∀ c, ∀ y : Geom (Input.fullGroup (A := A) b), QuotientGroup.mk y = c.val →
        ∃ z : Geom (Input.fullGroup (A := A) a),
          into (A := A) a z = x * into (A := A) b y * x⁻¹ ∧ QuotientGroup.mk z = (e c).val) ∧
  (DescentRationalXiStatement →
    ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
      (P : A.Parameters) (a b : A.Point),
    P.chi ⟨_, Set.mem_range_self a⟩ = P.chi ⟨_, Set.mem_range_self b⟩ →
    Nat.card (Input.FixedXi (A := A) a) = Nat.card (Input.FixedXi (A := A) b) ∧
    Nat.card (Obstructions (A := A) a) * Nat.card (Rational (A := A) a) =
      Nat.card (Obstructions (A := A) b) * Nat.card (Rational (A := A) b))

end Langlands.Stabilization.Descent
