import Langlands.Stabilization.Descent.DescentStrict
import Langlands.Stabilization.Descent.ParameterCoordinates

/-! # Marked torus coordinates and their representatives -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic PrenormParameters StableParameters DescentStrict

/-- The marking criterion at any origin, its invariance on a stable class in
coordinates with full centre, and the criterion at the pinned origin of a frame. -/
def DescentSourceTransportStatement : Prop :=
  (∀ {F : Type} [Field F] {C : Coordinates F} (p : Pair C) (t : C.T) (e : C.E),
    p.mu = C.present t e →
    (Marked p ↔ ∃ (z : C.Z) (y : C.T), t = z.val * (y / C.theta y)) ∧
    (∀ (z : C.Z) (y : C.T), t = z.val * (y / C.theta y) →
      p.mu = C.present 1 (z • e))) ∧
  (∀ {F : Type} [Field F] {C : Coordinates F}, FullCentre C →
    ∀ p q : Pair C, q.classOf = p.classOf →
      (Marked q ↔ Marked p) ∧ (Marked p → q.mu = p.mu ∧ FixedOrigin C p.mu)) ∧
  (∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    {A : MW.Frame L} {D : TwistedInnerForm θ L} (M : Model A D) (p : Pair M.coords)
    (t : A.T.Points), A.T.conorm t = p.mu →
    p.mu = M.present t (QuotientGroup.mk (1 : centre A)) ∧
    (Marked p ↔ ∃ (z : centre A) (y : A.T.Points), t = z.val * (y / A.T.twist y)))

end Langlands.Stabilization.Descent
