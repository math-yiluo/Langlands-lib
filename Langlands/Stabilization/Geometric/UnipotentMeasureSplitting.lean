import Langlands.Stabilization.Geometric.UnipotentLifts
import Langlands.Stabilization.Geometric.Descent.UnipotentCoordinates

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t s

namespace Langlands.Stabilization.Geometric

/-- The individual measure comparisons needed for central projection of
unipotent return, expressed on tensor tests and in basis coordinates. In
the proper Levi case the auxiliary test detects the added orbital class. -/
def UnipotentMeasureSplittingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}
    {B : Type t} [Fintype B] (P : A.D.UnipotentLifts B) (a : B → ℂ) (ρ : ℂ)
    (p : A.ζ.Part A.V), A.ζ.IsUnipotentPart A.V p →
    (∀ (Y : A.Enlargement S) {C : Type s} (Q : Y.SplitLifts C) (y : C) (u : Y.P.tests),
      A.D.orbital (Q.original y) ∈ A.D.Γunip →
      ((∀ f : A.T.space, ρ * (∑ x, a x * OrbitalLift.value (P.measure x) f) =
        OrbitalLift.value (Q.measure y) (Y.P.tensor f u)) ↔
      ∀ j, ρ * (∑ x, a x * P.coord ⟨p, j⟩ x) =
        (if A.D.orbital (Q.original y) = ⟨p, j⟩ then (1 : ℂ) else 0) *
          ((Q.ratio y : ℂ) * Y.P.unramifiedOrbital u (Q.added y)))) ∧
    (∀ (I : LeviInduction A) (Y : I.M.Enlargement S) {C : Type s} (Q : Y.SplitLifts C)
        (y : C) (R : ℂ) (t : Y.P.tests), Y.P.orbital (Q.added y) t ≠ 0 →
      (∀ q, q ≠ p → I.indΓ (I.M.D.orbital (Q.original y)) q = 0) →
      ((∀ f g, I.constantTerm f g →
        (ρ * ∑ x, a x * OrbitalLift.value (P.measure x) f) * Y.P.orbital (Q.added y) t =
          R * OrbitalLift.value (Q.measure y) (Y.P.tensor g t)) ↔
      ∀ j, ρ * (∑ x, a x * P.coord ⟨p, j⟩ x) =
        I.resΓ ⟨p, j⟩ (I.M.D.orbital (Q.original y)) * ((Q.ratio y : ℂ) * R)))

end Langlands.Stabilization.Geometric
