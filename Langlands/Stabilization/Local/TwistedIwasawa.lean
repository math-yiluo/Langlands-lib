import Langlands.Endoscopy.SimultaneousTransfer.LocalCoordinates

/-! # The Iwasawa integration map in a twisted rational chart -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.TwistedIwasawa

open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- Rational inner power, invariance of Haar measure and the change of
variables used to evaluate normalized induction on a section at `x`. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    (∃ n : ℕ, 0 < n ∧ ∃ z : rationalPoints X.G, ∀ g,
      (rationalPoints.mapEquiv X.α : rationalPoints X.G → rationalPoints X.G)^[n] g =
        z * g * z⁻¹) ∧
    MeasurePreserving (rationalPoints.mapEquiv X.α) X.D.dg X.D.dg ∧
    ∀ {M : SourceSpace F} (L : SourceLevi X M) (x : rationalPoints X.G),
      MeasurePreserving
        (fun q : rationalPoints M.G × (L.L.chart.U × L.L.chart.K) =>
          x⁻¹ * (rationalTwist X.α).right (L.L.chart.j q.1) (L.L.chart.uk q.2))
        (M.D.dg.prod (L.L.chart.du.prod L.L.chart.dk)) X.D.dg

#check Statement

end Langlands.Stabilization.Local.TwistedIwasawa
