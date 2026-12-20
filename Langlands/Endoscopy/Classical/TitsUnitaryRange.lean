import Langlands.Endoscopy.Classical.TitsUnitary
import Langlands.Endoscopy.Classical.TitsBlocks

/-! # Unitary transporters and the signed permutation on paired blocks -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Unitary

open EvenOrthogonal (Cuts)
open SplitBC (Family size)

variable (b : Family) {n : ℕ} {c d : Cuts n}

/-- The paired permutation of the absolute coordinates. A negative sign sends
an initial coordinate to the opposite member of the indicated pair. -/
def Paired (u : Signed n) (a : Signed (size b n)) : Prop :=
  a.valid .linear ∧ (∀ j : Fin (size b n), a.perm j.rev = (a.perm j).rev) ∧
    ∀ i, a.perm (SplitBC.row b i) =
      if u.flip i then (SplitBC.row b (u.perm i)).rev else SplitBC.row b (u.perm i)

def Corresponds (B : BlockMap c d) (a : Signed (size b n)) : Prop :=
  ∃ u : Signed n, BC.Corresponds B u ∧ Paired b u a

/-- The full absolute permutation of a unitary based relative map is determined
by the width-preserving signed permutation of its GL blocks and conversely. -/
def RangeStatement : Prop :=
  ∀ (b : Family) (n : ℕ) (c d : Cuts n),
    (∀ a : Signed (size b n), (level b c).Relative (level b d) a →
      ∃! B : BlockMap c d, Corresponds b B a) ∧
    (∀ B : BlockMap c d, ∃! a : Signed (size b n), Corresponds b B a) ∧
    ∀ (B : BlockMap c d) (a : Signed (size b n)), Corresponds b B a →
      (level b c).Relative (level b d) a

end Langlands.Endoscopy.ClassicalTits.Unitary
