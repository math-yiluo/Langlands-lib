import Langlands.Ngo.Nonstandard.ToralEquivariance
import Langlands.Ngo.Nonstandard.ToralComparisonProof

/-! # Equivariance on functions for paired root data -/

open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

/-- Compatible automorphisms intertwine the comparisons on toral functions and invariants. -/
theorem toralTransportComparison {A B : BasedDatum} (ψ : Isogeny A B)
    (R : Type*) [CommRing R] : ToralTransportComparisonStatement ψ R := by
  intro h₂ t c ht hc a b hab
  have h (f : toralAlgebra R B.X) : toralTransport R A.datum a (t f) =
      t (toralTransport R B.datum b f) :=
    ht.naturality h₂ a.weightEquiv.toLinearMap b.weightEquiv.toLinearMap hab f
  refine ⟨h, ?_⟩
  intro f
  apply Subtype.ext
  rw [invariantTransport_val, hc, hc, invariantTransport_val]
  exact h f.val

end Langlands.Ngo.Nonstandard
