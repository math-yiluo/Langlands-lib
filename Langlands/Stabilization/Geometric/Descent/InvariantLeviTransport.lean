import Langlands.Stabilization.Geometric.Descent.LeviTraceSystem

/-! # Invariant coefficient comparison by induction on proper Levis -/

open Langlands.Global

namespace Langlands.Stabilization.Geometric.Descent

/-- Arthur II (2.1) from the paired `V = S` expansions, the original
distribution identity and the proper weighted orbital integral identities.
The first conclusion is the step at a single pair, with the smaller
coefficient equalities explicit. The second is the simultaneous result. -/
def InvariantLeviTransportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} (L : LeviTraceSystem F S),
    L.Expansions → L.KernelIdentity → L.WeightedIdentity →
    (∀ i, (L.pair i).Extraction) →
    (∀ i, (∀ m, let A := L.pair (L.next i m)
      ∀ a, A.C.aEll a = A.B.aEll (A.P.invariant a)) → (L.pair i).InvariantIdentity) ∧
    ∀ i, (L.pair i).InvariantIdentity ∧
      ∀ a, (L.pair i).C.aEll a = (L.pair i).B.aEll ((L.pair i).P.invariant a)

end Langlands.Stabilization.Geometric.Descent
