import Langlands.Endoscopy.Classical.TitsMatrix
import Mathlib.Algebra.Group.Subgroup.Defs

/-! # Based Levi transport and the split central lattice -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits

/-- A level cocharacter cuts out the geometric Levi. The generator of the
Galois action is trivial, the last sign change, or negative reversal.
`extended` records adjoining the component in the full orthogonal group. -/
structure Levi (k : Kind) (n : ℕ) where
  level : Lattice n
  galois : Signed n
  extended : Bool

variable {k : Kind} {n : ℕ}

namespace Levi

/-- Dominance and descent of the level and positive system. -/
def Standard (L : Levi k n) : Prop :=
  (∀ r ∈ positive k n, 0 ≤ dotProduct r L.level) ∧
  (positive k n).image L.galois.act = positive k n ∧
  L.galois.act L.level = L.level

/-- Positive absolute Levi coroots. -/
def pos (L : Levi k n) : Finset (Lattice n) :=
  (positive k n).filter fun r => dotProduct r L.level = 0

/-- Cocharacters of the maximal split subtorus of the connected Levi center. -/
def splitCenter (L : Levi k n) : AddSubgroup (Lattice n) where
  carrier := {x | L.galois.act x = x ∧ ∀ r ∈ L.pos, dotProduct r x = 0}
  zero_mem' := ⟨map_zero _, fun _ _ => dotProduct_zero _⟩
  add_mem' := by
    rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
    exact ⟨by rw [map_add, hx, hy], fun r hr => by rw [dotProduct_add, ex r hr, ey r hr, add_zero]⟩
  neg_mem' := by
    rintro x ⟨hx, ex⟩
    exact ⟨by rw [map_neg, hx], fun r hr => by rw [dotProduct_neg, ex r hr, neg_zero]⟩

/-- The rational, Borel-preserving action on the absolute torus. The
component of the ambient group is unrestricted in type D. -/
def Relative (L M : Levi k n) (w : Signed n) : Prop :=
  w.valid k ∧ (∀ x, w.act (L.galois.act x) = M.galois.act (w.act x)) ∧
    L.pos.image w.act = M.pos

/-- When the Levi includes the outer component, the distinguished last pair
must stay the last pair. Both extensions must agree. -/
def FullRelative (L M : Levi k n) (w : Signed n) : Prop :=
  L.Relative M w ∧ L.extended = M.extended ∧
    (L.extended = true → ∀ i : Fin n, i.val + 1 = n → w.perm i = i)

end Levi

/-- A sum in the integral split central lattice, before evaluation at `-1`.
The component test for transporting the full Levi is unnecessary here. -/
def CentralLatticeStatement : Prop :=
  ∀ (k : Kind) (n : ℕ) (L M N : Levi k n), L.Standard → M.Standard → N.Standard →
    ∀ (a b : Signed n), L.Relative M a → M.Relative N b →
      L.Relative N (b.comp a) ∧
      (∀ r ∈ returning k a b, r ∉ L.pos) ∧
      defect k a b ∈ L.splitCenter

end Langlands.Endoscopy.ClassicalTits
