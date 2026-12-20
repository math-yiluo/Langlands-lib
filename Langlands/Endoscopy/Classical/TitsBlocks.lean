import Langlands.Endoscopy.Classical.TitsSplitBC
import Langlands.Endoscopy.Tempered.SplitBCSignedLiftStatement

/-! # Signed block maps between two standard flags -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits

open EvenOrthogonal (Cuts)
open Tempered

/-- Target-indexed transport of GL blocks, with a sign at each target block. -/
structure BlockMap {n m : ℕ} (c : Cuts n) (d : Cuts m) where
  perm : ↥d.ends ≃ ↥c.ends
  size : ∀ j, c.width (perm j) = d.width j
  sign : ↥d.ends → ZMod 2

namespace BlockMap

variable {n m : ℕ} {c : Cuts n} {d : Cuts m} (B : BlockMap c d)

def read {E : Type*} [Field E] (x : c.Blocks E) (j : ↥d.ends) :
    GeneralLinear (d.width j) E :=
  cast (congrArg (fun r => GeneralLinear r E) (B.size j)) (x (B.perm j))

def act {F E : Type*} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E)
    (hσ : σ * σ = 1) (x : c.Blocks E) : d.Blocks E :=
  fun j => flipBy (glTwist σ (d.width j) hσ) (B.sign j) (B.read x j)

def parity : ZMod 2 := ∑ j, B.sign j * (d.width j : ZMod 2)

def ofSelf (D : SignedBlocks c.width) : BlockMap c c := ⟨D.perm, D.size, D.sign⟩

def toSelf (C : BlockMap c c) : SignedBlocks c.width := ⟨C.perm, C.size, C.sign⟩

/-- For a source coordinate `i` in the block read by `j`, the target position
is equidistant from the left or right end according to the sign. -/
def position (j : ↥d.ends) (i : ℕ) : ℕ :=
  let u := i - c.start (B.perm j)
  if B.sign j = 0 then d.start j + u else j.val - 1 - u

/-- Signed absolute action on the paired axes in the initial GL blocks. -/
def Matches {r : ℕ} (a : Signed r) : Prop :=
  ∀ (j : ↥d.ends) (i : Fin r), c.start (B.perm j) ≤ i.val → i.val < (B.perm j).val →
    (a.perm i).val = B.position j i.val ∧ (a.flip i = true ↔ B.sign j ≠ 0)

end BlockMap

namespace BC

variable {n : ℕ} {c d : Cuts n}

/-- Type B or C relative action on GL blocks and residual axes. -/
def Corresponds (B : BlockMap c d) (a : Signed n) : Prop :=
  c.last = d.last ∧ B.Matches a ∧
    ∀ i : Fin n, c.last ≤ i.val → a.perm i = i ∧ a.flip i = false

/-- Exact correspondence in types B and C, in both directions. -/
def RangeStatement : Prop :=
  ∀ (b : SplitBC.Family) (n : ℕ) (c d : Cuts n),
    (∀ a : Signed n, (level b c).Relative (level b d) a →
      ∃! B : BlockMap c d, Corresponds B a) ∧
    (∀ B : BlockMap c d, ∃! a : Signed n, Corresponds B a) ∧
    ∀ (B : BlockMap c d) (a : Signed n), Corresponds B a → (level b c).Relative (level b d) a

end BC
end Langlands.Endoscopy.ClassicalTits
