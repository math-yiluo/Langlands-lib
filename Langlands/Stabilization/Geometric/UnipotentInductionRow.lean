import Langlands.Stabilization.Geometric.UnipotentInduction
import Langlands.Stabilization.Geometric.UnipotentLabelEquivalence
import Langlands.Stabilization.Geometric.UnipotentMeasureCoordinates

/-! # Rational support of a unipotent induction row -/

open Langlands.Global

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

open Descent

/-- The measured rational orbital evaluations admit linear interpolation.
A scaled unipotent induction expands in these evaluations exactly when its
coordinates outside the elliptic range vanish. Failure is detected on a
test annihilated by every measured rational orbit. -/
def UnipotentInductionRowStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    (K : ∀ i, Levels (A.G.component i).G), (∀ i, HyperspecialOutside A.V (K i)) →
    ∀ {B : Type t} [Fintype B] (P : A.D.UnipotentLifts B)
      (E : B ≃ ↥(A.G.rationalUnipotentLabels A.V)),
      (∀ x, (E x).val = (P.rep x).unipotentFactorClass) →
      (∃ L : (B → ℂ) →ₗ[ℂ] A.T.space, ∀ c x, OrbitalLift.value (P.measure x) (L c) = c x) ∧
      ∀ I : LeviInduction A, I.SemisimpleSupport →
      (∀ μ ∈ I.M.D.Γunip, ∀ z : ℂ,
        let supported := ∀ e ∈ A.D.Γunip, e ∉ A.D.Γell → z * I.resΓ e μ = 0
        (∀ b : B → ℂ, (∀ f g, I.constantTerm f g → z * I.M.D.invariant μ g =
          ∑ x, b x * OrbitalLift.value (P.measure x) f) ↔
          supported ∧ ∀ x, b x = z * I.resΓ (A.D.orbital (P.rep x).orbitalClass) μ /
            (P.ratio x : ℂ)) ∧
        (supported ↔ ∀ f g, I.constantTerm f g → (∀ x, OrbitalLift.value (P.measure x) f = 0) →
          z * I.M.D.invariant μ g = 0) ∧
        (¬supported → ∃ f : A.T.space, (∀ x, OrbitalLift.value (P.measure x) f = 0) ∧
          ∀ g, I.constantTerm f g → z * I.M.D.invariant μ g = 1)) ∧
      ∀ {H : Type t} (Q : I.M.D.UnipotentLifts H) (a : H → B → ℂ),
        (∀ f g, I.constantTerm f g → ∀ y,
          (∑ x, a y x * OrbitalLift.value (P.measure x) f) =
            OrbitalLift.value (Q.measure y) g) ↔
        (∀ y e, e ∈ A.D.Γunip → e ∉ A.D.Γell →
          I.resΓ e (I.M.D.orbital (Q.rep y).orbitalClass) = 0) ∧
        ∀ y x, a y x = (Q.ratio y : ℂ) *
          I.resΓ (A.D.orbital (P.rep x).orbitalClass) (I.M.D.orbital (Q.rep y).orbitalClass) /
            (P.ratio x : ℂ)

end Langlands.Stabilization.Geometric
