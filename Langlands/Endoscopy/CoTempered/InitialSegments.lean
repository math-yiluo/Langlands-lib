import Langlands.Endoscopy.CoTempered.NeighborSign

/-! # The two descriptions of the strings in AGIKMS Lemma 7.2.2(2) -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped Classical

universe u
variable {W : Type u} [DecidableEq W]

/-- The classes with positive even multiplicity at length one. -/
def initialEven (φ : Multiset (W × ℕ)) : Finset W :=
  (φ.map Prod.fst).toFinset.filter fun b => (b, 1) ∈ φ ∧ Even (φ.count (b, 1))

/-- The upper endpoint of the segment starting at zero. In the application the
largest length over an element of `initialEven φ` is odd, equal to `2*y+1`. -/
def initialY (φ : Multiset (W × ℕ)) (b : W) : ℕ := (lengths φ b).sup id / 2

/-- Only these classes contribute positive exponents to the standard module. -/
def initialPositive (φ : Multiset (W × ℕ)) : Finset W :=
  (initialEven φ).filter fun b => 0 < initialY φ b

/-- Two blocks removed for a single class, with repetition at `y = 0`. -/
def removedPair (b : W) (y : ℕ) : Multiset (W × ℕ) := {(b, 1), (b, 2*y+1)}

/-- Each triple is a Weil class, a doubled twist and a Deligne length. -/
def shiftedPair (b : W) (y : ℕ) : Multiset (W × ℤ × ℕ) :=
  {(b, (y : ℤ), y+1), (b, -(y : ℤ), y+1)}

/-- Mark a tempered block by its zero real twist. -/
def zeroTwist (x : W × ℕ) : W × ℤ × ℕ := (x.1, 0, x.2)

/-- Blocks retained after processing the indicated classes. -/
def initialRest (φ : Multiset (W × ℕ)) (A : Finset W) : Multiset (W × ℕ) :=
  φ - ∑ b ∈ A, removedPair b (initialY φ b)

/-- The real twists after applying the segment replacements indexed by `A`. -/
def initialTwists (φ : Multiset (W × ℕ)) (A : Finset W) : Multiset (W × ℤ × ℕ) :=
  ((initialRest φ A).map zeroTwist) + ∑ b ∈ A, shiftedPair b (initialY φ b)

/-- The finite multiset calculation in the passage from the standard module to the
parameter. The only parity input needed here concerns classes present at length one. -/
def InitialSegmentsStatement : Prop :=
  ∀ {W : Type u} [DecidableEq W] (φ : Multiset (W × ℕ)),
    (∀ b d, (b, 1) ∈ φ → (b, d) ∈ φ → Odd d) →
    (∀ b ∈ initialEven φ, (b, 2 * initialY φ b + 1) ∈ φ ∧
      ∀ d, (b, d) ∈ φ → d ≤ 2 * initialY φ b + 1) ∧
    (∀ A ⊆ initialEven φ, initialRest φ A + (∑ b ∈ A, removedPair b (initialY φ b)) = φ) ∧
    (∀ b, (b, 1) ∈ initialRest φ (initialPositive φ) ↔ (b, 1) ∈ φ) ∧
    initialTwists φ (initialEven φ) = initialTwists φ (initialPositive φ)

end Langlands.Endoscopy.CoTempered
