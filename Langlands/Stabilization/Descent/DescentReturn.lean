import Langlands.Stabilization.Descent.DescentCycles

/-! # Rank and root pairings under the first return -/

set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters
open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound DescentRank

namespace DescentGeometry

/-- The rank bound after folding by the first return on a single factor. -/
def rankRoom (r : ℕ) : Shape → Prop
  | .evenA m | .oddA m => r ≤ m
  | .orthogonal m => 4 ≤ m ∧ r < m
  | .exceptional => r ≤ 4
  | .triality => r ≤ 2

/-- Consequences of the return action on all roots of the selected factor. -/
structure Cycle.ReturnBounds {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {A : Input F V} {P : A.Parameters} {p : Pair P.source} {G B : Pinned F}
    {T : Triple G B} {W : Row P p T} {i : Vertex B} (D : Cycle W i) : Prop where
  positive : 0 < D.R.copies
  rank : rankRoom (D.R.copies * Nat.card (component i)) D.R.host
  path : ∀ m, D.R.host = .evenA m → ∀ x : D.factor,
    D.length x = 1 → x.val.toRoot.Long
  ordinary : (∀ m, D.R.host ≠ .evenA m) → ∀ x : D.factor, ¬ x.val.toRoot.Short
  fixed : ∀ m, D.R.host = .oddA m → ∀ x y : D.factor,
    D.length x = 1 → D.length y = 1 → Even (W.cartan x.val y.val)
  fork : ∀ m, D.R.host = .orthogonal m → ∀ x y : D.factor,
    D.length y = 2 → Even (W.cartan x.val y.val + W.cartan x.val (D.turn y).val)

end DescentGeometry

open DescentGeometry

/-- The rank of the translated components and restrictions on the absolute roots. -/
def DescentReturnStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
    (W : Row P p T) (i : Vertex B) (D : Cycle W i),
    W.Realized → D.Valid → D.ReturnBounds

end Langlands.Stabilization.Descent
