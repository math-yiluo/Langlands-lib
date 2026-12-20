import Langlands.Endoscopy.Classical.TitsLevi
import Langlands.Endoscopy.Classical.TitsPinning
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # The signed action on the absolute lattice and coroot signs -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits

variable {n : ℕ}

def Signed.inverse (w : Signed n) : Signed n :=
  ⟨w.perm.symm, fun i => w.flip (w.perm.symm i)⟩

open scoped Pointwise

/-- Elementary action identities, with sign stability for the absolute coroots.
Orthogonality and the inverse formulas include the negative reversal in type A. -/
def RootActionStatement : Prop :=
  ∀ (n : ℕ) (w : Signed n),
    (∀ x, (Signed.identity n).act x = x) ∧
    (∀ (b : Signed n) x, (b.comp w).act x = b.act (w.act x)) ∧
    (∀ x, w.inverse.act (w.act x) = x) ∧
    (∀ x, w.act (w.inverse.act x) = x) ∧
    Function.Bijective w.act ∧
    (∀ x y, dotProduct (w.act x) (w.act y) = dotProduct x y) ∧
    ∀ k : Kind,
      Disjoint (positive k n) (-positive k n) ∧
      (w.valid k → w.inverse.valid k ∧
        (∀ b : Signed n, b.valid k → (b.comp w).valid k) ∧
        ∀ r ∈ positive k n ∪ -positive k n, w.act r ∈ positive k n ∪ -positive k n)

end Langlands.Endoscopy.ClassicalTits
