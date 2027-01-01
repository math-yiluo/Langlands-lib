import Langlands.Stabilization.Descent.UnitaryAction
import Langlands.Stabilization.Descent.UnitaryDescent
import Langlands.Stabilization.Descent.ParameterChambers

/-! # The weight of the returning double class for the unitary identity -/

noncomputable section
open Filter
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Stabilization.Descent

open Global TwistedElliptic TwistedElliptic.Centralizer PrenormParameters UnitaryOrbit
open Endoscopy.SimultaneousTransfer

/-- The counts in VII.8.4 (3)–(4) at the actual rational identity. Any finite
representative family can be chosen to include the base transporter. -/
def UnitaryMultiplicityStatement : Prop :=
  ∀ (C : Chart) (F : Diagonal C) (x : Geom C.L.group) (p : MW.Parameter F.A C.D),
    C.m x = g C.a → F.realizes x p →
    ∀ (M : Model F.A C.D) (B : PrenormParameters.Comparison M) (H : ChamberComparison B),
      let n := Nat.card (H.H.fix (B.pair p.val))
      let k := ((stablePoints C.hG C.θ 1).subgroupOf ((rationalTwist C.θ).centralizer 1)).index
      n = 1 ∧ k = 1 ∧
      ∀ (U : C.Levels), (∀ᶠ v in cofinite, 1 ∈ U v) →
        let P := C.places U
        ∀ᶠ V : Finset (Place ℚ) in atTop, ∀ R, P.Represents V R →
          let E := {d : R // C.returns d.val.val}
          Nat.card E = 1 ∧ Nat.card E * k = n ∧
          (∀ a : ℂ, (n : ℂ)⁻¹ * (∑ _ : E, (k : ℂ) * a) = a) ∧
          ∃ R₁, P.Represents V R₁ ∧ P.D.base ∈ R₁ ∧
            ∀ y : P.D.Y, ¬ C.returns y.val → (y ∈ R₁ ↔ y ∈ R)

end Langlands.Stabilization.Descent
