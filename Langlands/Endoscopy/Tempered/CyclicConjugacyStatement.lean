import Langlands.Endoscopy.Tempered.SplitPinnedProof
import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement

/-! # Rational cyclic nilpotent orbits in split types B and C -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open MulAction

/-- Multiply just the long simple coefficient in type C by the parameter. -/
def principalWeight (b : Family) {n : ℕ} {F : Type} [Field F] (c : Fin n → F) (a : Fˣ)
    (i : Fin n) : F :=
  if b = .sp ∧ i.val + 1 = n then (a : F) * c i else c i

/-- An opposite simple sum with these coefficients, as an infinitesimal isometry. -/
def principalRepresentative (b : Family) {n : ℕ} {F : Type} [Field F] [CharZero F]
    (c : Fin n → F) (a : Fˣ) : lieSpace b n F :=
  ⟨∑ i, principalWeight b c a i • negativeSimple b F i,
    Pinned.opposite_skew (principalWeight b c a)⟩

/-- These representatives exhaust the orbits with maximal nilpotence index.
There is one orbit in type B and in rank zero. In positive rank in type C
the orbit parameter is taken modulo squares. -/
def CyclicConjugacyStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (b : Family) (n : ℕ) (c : Fin n → F),
    (∀ i, c i ≠ 0) →
    let G := points b n F
    letI := adjointAction b n F
    let Y := principalRepresentative b c
    (∀ X : lieSpace b n F, (∀ k : ℕ, X.val ^ k = 0 ↔ size b n ≤ k) ↔
      ∃ a : Fˣ, X ∈ orbit G (Y a)) ∧
    (∀ a a' : Fˣ, Y a ∈ orbit G (Y a') ↔ b = .oddSO ∨ n = 0 ∨ IsSquare (a / a'))

end Langlands.Endoscopy.SplitBC
