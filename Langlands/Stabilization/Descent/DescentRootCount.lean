import Langlands.Stabilization.Descent.DescentNumbering

/-! # Signed root counts by scale for the nonstandard components -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound

namespace DescentGeometry

/-- Count both signs in the second system, at the given coroot scale. -/
def rootCount {F : Type} [Field F] {G B : Pinned F} (T : Triple G B) (i : Vertex B)
    (x : ℚ) : ℕ :=
  Nat.card {j : B.datum.I //
    (∃ b ∈ component i, B.datum.datum.pairing j b.val ≠ 0) ∧ T.b j = x}

/-- The counts at the two scales needed to fill a cycle. -/
def EnoughRoots (c : ℚ → ℕ) (a : ℚ) : Kind → Prop
  | .identity => False
  | .BC n => 2 * n * (n - 1) ≤ c a ∧ 2 * n ≤ c (2 * a)
  | .CB n => 2 * n ≤ c a ∧ 2 * n * (n - 1) ≤ c (2 * a)
  | .F4 => 24 ≤ c a ∧ 24 ≤ c (2 * a)
  | .G2 => 6 ≤ c a ∧ 6 ≤ c (3 * a)

end DescentGeometry

open DescentGeometry

/-- Lower bounds from the simultaneous numbering of the simple roots. -/
def DescentRootCountStatement : Prop :=
  ∀ {F : Type} [Field F] {G B : Pinned F} (T : Triple G B) (i : Vertex B)
    (a : ℚ) (k : Kind), 0 < a → Numbered T i a k → EnoughRoots (rootCount T i) a k

end Langlands.Stabilization.Descent
