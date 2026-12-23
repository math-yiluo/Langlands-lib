import Langlands.Endoscopy.Classical.TitsMatrix

/-! # Assigning paired torus coordinates to prescribed bands -/

namespace Langlands.Endoscopy.ClassicalTits

/-- The desired weights on positions, and the bands to which the given
torus entries belong. An entry may lie in no band. -/
structure ChamberBands (k : Kind) (n : ℕ) where
  weight : Coord k n → ℤ
  band : Coord k n → ℤ → Prop
  weight_rev : ∀ i, weight i.rev = -weight i
  band_rev : ∀ i z, band i.rev z ↔ band i (-z)
  unique : ∀ i z t, band i z → band i t → z = t
  middle : ∀ i, i.rev = i → band i 0

namespace ChamberBands
variable {k : Kind} {n : ℕ} (A : ChamberBands k n)

/-- Each position receives one coordinate in the required band. -/
def Admits : Prop :=
  ∃ p : Equiv.Perm (Coord k n), ∀ i, A.band (p i) (A.weight i)

/-- A signed permutation giving such an assignment by its action on pairs. -/
def Fits (w : Signed n) : Prop := ∀ i, A.band (row k w i) (A.weight i)
end ChamberBands

/-- Reversal symmetry permits a signed assignment. A pair of weight zero
allows either parity. For strictly positive left weights the flip count is
forced. Matching the left coordinates compares assignments across types. -/
def SignedChamberStatement : Prop :=
  ∀ {n : ℕ} {k : Kind}, k ≠ .linear → ∀ A : ChamberBands k n,
    (A.Admits ↔ ∃ w, A.Fits w) ∧
    (∀ w, A.Fits w → ∀ i, A.weight (left k i) = 0 →
      ∃ v, A.Fits v ∧ v.flips.card % 2 ≠ w.flips.card % 2) ∧
    ((∀ i, 0 < A.weight (left k i)) →
      ∀ w v, A.Fits w → A.Fits v → w.flips.card = v.flips.card) ∧
    ∀ {k' : Kind}, k' ≠ .linear → ∀ B : ChamberBands k' n,
      (∀ i, A.weight (left k i) = B.weight (left k' i)) →
      (∀ i z, A.band (left k i) z ↔ B.band (left k' i) z) →
      (A.Admits ↔ B.Admits) ∧ ∀ w, A.Fits w ↔ B.Fits w

end Langlands.Endoscopy.ClassicalTits
