import Langlands.GroupScheme.IdentityComponentRationalQuotient
import Langlands.Stabilization.Descent.CentralizerDescent
import Langlands.Stabilization.TwistedElliptic.StableIndex

/-! # Rational components and the cohomological kernel in the descent index -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients TwistedElliptic
attribute [local instance] Input.fullGroupSmooth Input.fullGroupAffine

namespace DescentRationalXi

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A : Input F V} (a : A.Point)

/-- Components admitting a rational representative. -/
abbrev Rational := IdentityComponent.RationalComponentQuotient (Input.fullGroup (A := A) a)

/-- The classes in the connected centralizer becoming neutral in the full one. -/
abbrev Obstructions := GaloisH1.Kernel (identityComponentι (Input.fullGroup (A := A) a))

end DescentRationalXi

open DescentRationalXi

/-- The product decomposition is an equivalence of sets, with no preferred
choice of a component above each cohomology class. -/
def DescentRationalXiStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    (a : A.Point),
    Nonempty (Input.FixedXi (A := A) a ≃
      Obstructions (A := A) a × Rational (A := A) a) ∧
    Nat.card (Input.FixedXi (A := A) a) =
      Nat.card (Obstructions (A := A) a) * Nat.card (Rational (A := A) a) ∧
    (Nat.card (Input.FixedXi (A := A) a) = 1 ↔
      Subsingleton (Obstructions (A := A) a) ∧
      Function.Surjective (rationalPoints.map (identityComponentι (Input.fullGroup (A := A) a))))

end Langlands.Stabilization.Descent
