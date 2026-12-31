import Langlands.Stabilization.Descent.DescentRationalXi
import Langlands.Stabilization.TwistedElliptic.LocalComponentBounds

/-! # Component orders in global descent and twisted elliptic stabilization -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients TwistedElliptic DescentRationalXi
open GroupScheme.GaloisPointComparison
attribute [local instance] Input.fullGroupSmooth Input.fullGroupAffine

/-- Inversion interchanges the two coset conventions. The map from rational
components to fixed geometric components has defect measured by the kernel
of the inclusion on pointed cohomology. -/
def DescentEllipticXiStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
      (a : A.Point),
    let Z := Input.fullGroup (A := A) a
    Finite (Input.FixedXi (A := A) a) ∧
    ∃ (e : Rational (A := A) a ≃ Components.Image Z F)
      (f : Input.FixedXi (A := A) a ≃ Components.Fixed Z F),
      (∀ r : rationalPoints Z, e (IdentityComponent.rationalComponentProjection Z r) =
        Quotient.mk _ (rationalCoeffEquiv F Z r)⁻¹) ∧
      (∀ c, ∀ g : Geom Z, QuotientGroup.mk g = c.val →
        (f c).val = Quotient.mk _ g⁻¹) ∧
      ∀ (r : rationalPoints Z) c, QuotientGroup.mk (geometricPoint r) = c.val ↔
        Components.toFixed Z F (e (IdentityComponent.rationalComponentProjection Z r)) = f c) ∧
  (DescentRationalXiStatement →
    ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
      (a : A.Point),
    let Z := Input.fullGroup (A := A) a
    let n := Components.orders Z F
    Finite (Obstructions (A := A) a) ∧
    n.2 = Nat.card (Input.FixedXi (A := A) a) ∧
    n.2 = Nat.card (Obstructions (A := A) a) * n.1 ∧
    (n.1 : ℚ) / n.2 = (Nat.card (Obstructions (A := A) a) : ℚ)⁻¹ ∧
    (Function.Surjective (Components.toFixed Z F) ↔ Subsingleton (Obstructions (A := A) a)) ∧
    (Nat.card (Input.FixedXi (A := A) a) = 1 ↔
      n.1 = 1 ∧ Function.Surjective (Components.toFixed Z F)))

end Langlands.Stabilization.Descent
