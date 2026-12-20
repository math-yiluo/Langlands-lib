import Langlands.Endoscopy.Classical.TitsRootAction

/-! # Absolute roots, diagonal cocharacters and the Langlands–Shelstad factor -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits

open scoped Pointwise

universe u

/-- In these coordinates the absolute roots are the coroots of the dual kind. -/
def Kind.dual : Kind → Kind
  | .linear => .linear
  | .odd => .symplectic
  | .symplectic => .odd
  | .even => .even

/-- The coroot of a root, or the root of a coroot, in the coordinate basis.
Only the values on the corresponding absolute systems are used. -/
def counterpart {n : ℕ} (r : Lattice n) : Lattice n := fun i => 2 * r i / dotProduct r r

/-- The prescribed matrices transport the absolute torus by the signed action.
The sum in the product formula is the coroot sum indexed by absolute roots.
The signed action moves the discrepancy to the target side. -/
def CompatibilityStatement : Prop :=
  ∀ (k : Kind) (n : ℕ),
    (positive k.dual n).image counterpart = positive k n ∧
    (∀ r ∈ positive k.dual n ∪ -positive k.dual n,
      counterpart (counterpart r) = r ∧ dotProduct r (counterpart r) = 2 ∧
      counterpart (-r) = -counterpart r ∧ ∀ g : Signed n,
        counterpart (g.act r) = g.act (counterpart r)) ∧
    ∀ (a b : Signed n), a.valid k → b.valid k →
      (returning k.dual a b).image counterpart = returning k a b ∧
      defect k a b = ∑ r ∈ returning k.dual a b, counterpart r ∧
      (b.comp a).act (defect k a b) = defect k b.inverse a.inverse ∧
      ∀ (K : Type u) [Field K] [CharZero K],
        (∀ (x : Lattice n) (t : Kˣ),
          matrix k K a * torus k K x t = torus k K (a.act x) t * matrix k K a) ∧
        matrix k K b * matrix k K a =
          torus k K (defect k b.inverse a.inverse) (-1) * matrix k K (b.comp a)

end Langlands.Endoscopy.ClassicalTits
