import Langlands.Stabilization.Descent.NonstandardBound

/-! # Rank and equality cases of the nonstandard induction bound -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Nonstandard.Bound

namespace DescentRank

/-- Simple ambient factors surviving the subsystem exclusions of III.6.1.
The last case has a diagram automorphism of order three. -/
inductive Shape
  | evenA (m : ℕ)
  | oddA (m : ℕ)
  | orthogonal (m : ℕ)
  | exceptional
  | triality

def Shape.dim : Shape → ℕ
  | .evenA m => (2 * m + 1)^2 - 1
  | .oddA m => 4 * m^2 - 1
  | .orthogonal m => m * (2 * m - 1)
  | .exceptional => 78
  | .triality => 28

/-- The nonconstant cases after the root-system exclusions. The degree
counts the orthogonal copies in one simple ambient factor. -/
inductive Fits : Kind → Shape → ℕ → Prop
  | evenB {n m d} (rank : 2 ≤ n) (room : d * n ≤ m) : Fits (.BC n) (.evenA m) d
  | oddB {n m d} (rank : 2 ≤ n) (room : d * n ≤ m) : Fits (.BC n) (.oddA m) d
  | orthogonalB {n m d} (rank : 2 ≤ n) (size : 4 ≤ m) (room : d * n < m) :
      Fits (.BC n) (.orthogonal m) d
  | exceptionalB {n d} (rank : 2 ≤ n) (room : d * n ≤ 4) : Fits (.BC n) .exceptional d
  | oddC {n m d} (rank : 3 ≤ n) (room : d * n ≤ m) : Fits (.CB n) (.oddA m) d
  | exceptionalC {n d} (rank : 3 ≤ n) (room : d * n ≤ 4) : Fits (.CB n) .exceptional d
  | rankTwo {H d} (small : Fits (.BC 2) H d) : Fits (.CB 2) H d
  | f4 : Fits .F4 .exceptional 1
  | g2 : Fits .G2 .triality 1

/-- The rank configurations of the particular foldings. The two
orientations at rank two have the same cost. -/
def Full : Kind → Shape → Prop
  | .BC n, .oddA m => n = 2 ∧ m = n
  | .BC n, .orthogonal m => m = n + 1
  | .CB n, .oddA m => m = n
  | .CB n, .orthogonal m => n = 2 ∧ m = n + 1
  | .F4, .exceptional => True
  | .G2, .triality => True
  | _, _ => False

end DescentRank

open DescentRank

/-- The inequalities left to the reader on p. 379 and their equality
cases used in the strict comparison on p. 382. -/
def DescentRankStatement : Prop :=
  ∀ {k : Kind} {H : Shape} {d : ℕ}, 0 < d → Fits k H d →
    d * k.cost ≤ H.dim ∧ (d * k.cost = H.dim ↔ d = 1 ∧ Full k H)

end Langlands.Stabilization.Descent
