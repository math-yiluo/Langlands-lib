import Langlands.Stabilization.Descent.DescentNumbering
import Langlands.Stabilization.Descent.DescentReturn

/-! # Rank and pairing restrictions on a component inside a cycle -/

set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound DescentRank

namespace DescentGeometry

variable {F : Type} [Field F] {G B : Pinned F} (T : Triple G B) (i : Vertex B)

/-- Pairings on the first side at the specified level of `b`. -/
def evenAt (x : ℚ) : Prop :=
  ∀ u v : component i, scales T i u = x → scales T i v = x →
    Even (G.datum.datum.pairing (T.τ u.val.val) (T.τ v.val.val))

/-- The constraints imposed by the folded system on a numbered component. -/
def FoldLimits (a : ℚ) (k : Kind) (H : Shape) (d : ℕ) : Prop :=
  0 < d ∧ rankRoom (d * Nat.card (component i)) H ∧
  (k = .G2 ↔ H = .triality) ∧
  match H with
  | .evenA _ | .orthogonal _ => evenAt T i (2 * a)
  | .oddA _ => evenAt T i a
  | .exceptional | .triality => True

end DescentGeometry

open Global GeometricCoefficients StableParameters DescentGeometry

/-- Rank, ratio and parity restrictions from the actual first-return action. -/
def DescentFoldStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
    (W : Row P p T) (i : Vertex B) (D : Cycle W i) (a : ℚ) (k : Kind),
    W.Realized → D.Valid → D.ReturnBounds → 0 < a → Numbered T i a k →
    FoldLimits T i a k D.R.host D.R.copies

end Langlands.Stabilization.Descent
