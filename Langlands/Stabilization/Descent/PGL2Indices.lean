import Langlands.Stabilization.Descent.PGL2Centralizer
import Langlands.Stabilization.Descent.DescentNeutral
import Langlands.Stabilization.Descent.DescentEllipticXi

/-! # Rational, geometric and fixed component counts at the projective involution -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients TwistedElliptic

namespace PGL2Involution

variable {V : Finset (Place ℚ)} {A : Input ℚ V}

/-- The untwisted rational point with the specified lift. -/
def AtPoint (a : A.Point) : Prop :=
  A.X.twist = Iso.refl A.G ∧ ∃ q : GLscheme ⟶ A.G, IsAdjointQuotient q ∧ a.val = point q

/-- Both component conventions, and the actual rational classes entering VII.1.9. -/
def Counts (a : A.Point) : Prop :=
  Nat.card (DescentRationalXi.Rational (A := A) a) = 2 ∧
  Nat.card (Geom (Input.fullGroup (A := A) a) ⧸ DescentXi.connected (A := A) a) = 2 ∧
  Nat.card (Input.FixedXi (A := A) a) = 2 ∧
  Nat.card (DescentRationalXi.Obstructions (A := A) a) = 1 ∧
  Centralizer.iota A.X.group.reductive A.X.twist a.val = 2 ∧
  Centralizer.tildeIota A.X.group.reductive A.X.twist a.val = 2 ∧
  ¬ DescentNeutral.Test (A := A) a ∧
  A.X.space.orbit a = A.globalOrbit a ∧
  ∀ P : A.Parameters, {C | P.label C = P.chi ⟨_, Set.mem_range_self a⟩} =
    ({⟨A.globalOrbit a, Set.mem_range_self a⟩} : Set A.GlobalClass)

end PGL2Involution

open PGL2Involution

/-- Component and orbit calculations in any input having the specified group and point. -/
def PGL2IndicesStatement : Prop :=
  PGL2InvolutionStatement → PGL2QuotientStatement → PGL2CentralizerStatement →
    ∀ {V : Finset (Place ℚ)} {A : Input ℚ V} (a : A.Point),
      AtPoint (A := A) a → Counts (A := A) a

end Langlands.Stabilization.Descent
