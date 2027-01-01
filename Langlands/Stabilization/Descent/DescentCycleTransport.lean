import Langlands.Stabilization.Descent.DescentCycles

/-! # Changing the representative of a descended component -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters Endoscopy.Nonstandard
open Nonstandard Nonstandard.Bound DescentStrict DescentGeometry

/-- Transport across equal or Galois-conjugate simple components. The cycles
are matched by their root sets. Within a cycle the factor can change by a twist. -/
def DescentCycleTransportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
    (W : Row P p T), W.Realized → ∀ (i j : Vertex B) (σ : Gal F),
      componentSet j = (B.pin.galoisAction σ).indexEquiv '' componentSet i →
      W.support j = W.gal σ '' W.support i ∧
      (∀ k : Kind, Profile (scales T i) k ↔ Profile (scales T j) k) ∧
      ∀ (D : Cycle W i) (E : Cycle W j), D.Valid → E.Valid →
        (∃ e : D.R.Ω ≃ E.R.Ω, (∀ u, E.roots (e u) = D.roots u) ∧
          (∀ (τ : Gal F) u, e (τ • u) = τ • e u) ∧
          (∀ u, E.R.mass (e u) = D.R.mass u) ∧ e (σ • D.R.cycle) = E.R.cycle) ∧
        (∃ n : ℤ, E.factor = (W.twist ^ n) '' (W.gal σ '' D.factor)) ∧
        E.R.period = D.R.period ∧ E.R.host = D.R.host ∧ E.R.copies = D.R.copies ∧
        E.R.total = D.R.total ∧
        (∀ k n, E.R.Saturated k n ↔ D.R.Saturated k n)

end Langlands.Stabilization.Descent
