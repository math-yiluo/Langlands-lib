import Langlands.Endoscopy.GenericIntertwining.ClassicalFold
import Mathlib.Data.Fin.Rev

/-! # Orbit-sum fibres for classical Galois actions -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits
open scoped Classical

namespace ClassicalFold

variable {k : Kind} {n : ℕ}

/-- The three coordinate actions for a quasi-split classical group. -/
def Form (L : Levi k n) : Prop :=
  (∀ x, L.galois.act x = x) ∨
  (k = .even ∧ ∀ x (i : Fin n), L.galois.act x i =
    if i.val + 1 = n then -x i else x i) ∨
  (k = .linear ∧ ∀ x (i : Fin n), L.galois.act x i = -x i.rev)

/-- The odd unitary case in which the middle coordinate is fixed by reversal. -/
def OddUnitary (L : Levi k n) : Prop := k = .linear ∧ n % 2 = 1 ∧
  ∀ x (i : Fin n), L.galois.act x i = -x i.rev

def fibre (L : Levi k n) (z : Lattice n) := (positive k n).filter fun α => fold L α = z

/-- The exchanged pair, the fixed singleton, or their union in the presence
of a double root. -/
def Classified (L : Levi k n) (z : Lattice n) : Prop :=
  L.galois.act z = z ∧
  ((¬OddUnitary L ∧ z ∈ positive k n ∧ fibre L z = {z}) ∨
   ∃ α ∈ positive k n, L.galois.act α ≠ α ∧ z = α + L.galois.act α ∧
    ((z ∉ positive k n ∧ fibre L z = {α, L.galois.act α}) ∨
     (OddUnitary L ∧ z ∈ positive k n ∧ fibre L z = {z, α, L.galois.act α})))

end ClassicalFold

open ClassicalFold

/-- The exact positive fibres of the orbit-sum labels. -/
def ClassicalOrbitFibreStatement : Prop :=
  ∀ (k : Kind) (n : ℕ) (L : Levi k n), L.Standard → Form L →
    ∀ z ∈ labels L, Classified L z

end Langlands.Endoscopy.GenericIntertwining
