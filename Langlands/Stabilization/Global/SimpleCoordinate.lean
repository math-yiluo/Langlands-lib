import Langlands.Stabilization.Global.FamilyLifting
import Langlands.Endoscopy.SimultaneousTransfer.Filtration

/-! # Lifting one simple coordinate by the proper Levi filtration -/

noncomputable section
set_option autoImplicit false
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Global

universe u v w x y r

variable {D : Diagram.{u,v,w}}

/-- Filter a single stable quotient by the vanishing of its relevant restrictions. -/
def coordinateBelow (L : Layers D) (e : D.E) (n : ℕ) (g : (D.stable (D.top e)).Q) : Prop :=
  ∀ (s : D.Relevant e) p, L.label (D.pair e s) = some p → n ≤ L.degree p →
    D.restrict e s g = 0

/-- Conditions on the restriction of outer-invariant classes. In particular,
two occurrences of the same proper pair must give the same value. -/
structure SimpleRestrictions (L : Layers D) (e : D.E) : Prop where
  irrelevant : ∀ g ∈ D.fixed (D.top e), ∀ s, D.auxRestrict e s g = 0
  agree : ∀ g ∈ D.fixed (D.top e), ∀ s t, D.pair e s = D.pair e t →
    HEq (D.restrict e s g) (D.restrict e t g)
  leading : ∀ n g, g ∈ D.fixed (D.top e) → coordinateBelow L e (n+1) g →
    ∀ s p, L.label (D.pair e s) = some p → L.degree p = n →
      D.restrict e s g ∈ L.stableCusp (D.pair e s) ⊓ D.fixed (D.pair e s)

/-- The slice evaluations include the twisted matching rows and take stable
values in the fixed quotient, in the same regular coordinates. -/
def OrbitalPair.Realizes {X : Type x} {Y : Type y} {R : Type r}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (B : OrbitalPair X Y R) (e : D.E) (m : D.Rows) : Prop :=
  ∃ j : R → (m e).regular,
    (∀ f : D.source.Test, ∃ x, ∀ i, B.transfer x i = (m e).row (j i) f) ∧
    ∀ y, ∃ g ∈ D.fixed (D.top e), ∀ i,
      B.stable y i = (D.stable (D.top e)).eval (j i).val g

/-- An image theorem on one elliptic coordinate, and the corresponding
local lifting conclusion on any realization by slice evaluations. -/
def SimpleCoordinateStatement : Prop :=
  ∀ {D : Diagram.{u,v,w}} (L : Layers D) (e : D.E)
    (T : D.source.Q →ₗ[ℂ] D.Elliptic) (U : D.source.Q →ₗ[ℂ] D.Extended),
    L.SourceGrading → L.ProperLifting → L.Comparison T U →
    D.cuspidalTarget ≤ D.cuspidal.map T → SimpleRestrictions L e →
    LinearMap.range ((LinearMap.proj e).comp T) = D.fixed (D.top e) ∧
    ∀ (m : D.Rows), D.Transfers m T →
      ∀ {X : Type x} {Y : Type y} {R : Type r}
        [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
        (B : OrbitalPair X Y R), B.Realizes (D := D) e m → B.Lifts

end Langlands.Stabilization.Global
