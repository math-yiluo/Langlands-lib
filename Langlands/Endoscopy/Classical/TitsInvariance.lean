import Langlands.Endoscopy.Classical.TitsRootAction

/-! # Levi reflections and invariant sets in the absolute coroot lattice -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits

open scoped Pointwise

variable {n : ℕ} {k : Kind}

/-- Reflection normal to a nonzero lattice vector, with denominators cleared. -/
def Reflects (r : Lattice n) (s : Signed n) : Prop :=
  r ≠ 0 ∧ ∀ x, dotProduct r r • (x - s.act x) = (2 * dotProduct r x) • r

/-- Symmetries preserving the sign test as a set and fixing the split center
pointwise. The absolute coroot system is preserved without a choice of signs. -/
def Levi.Symmetry (L : Levi k n) (a b g : Signed n) : Prop :=
  (∀ x ∈ L.splitCenter, g.act x = x) ∧
  (∀ r ∈ positive k n ∪ -positive k n, g.act r ∈ positive k n ∪ -positive k n) ∧
  (returning k a b).image g.act = returning k a b

/-- The source Levi reflections and Galois generator preserve the returning set.
The sum of any invariant finite set belongs to the split central lattice. -/
def InvarianceStatement : Prop :=
  ∀ (k : Kind) (n : ℕ) (L M N : Levi k n), L.Standard → M.Standard → N.Standard →
    ∀ (a b : Signed n), L.Relative M a → M.Relative N b →
      L.Symmetry a b L.galois ∧
      (∀ r ∈ L.pos, ∃ s : Signed n, Reflects r s ∧ L.Symmetry a b s) ∧
      ∀ S : Finset (Lattice n),
        (∀ g : Signed n, L.Symmetry a b g → S.image g.act = S) →
        (∑ r ∈ S, r) ∈ L.splitCenter

end Langlands.Endoscopy.ClassicalTits
