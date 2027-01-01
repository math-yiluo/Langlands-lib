import Langlands.Stabilization.Descent.GeometricCoefficients

/-! # The maximal datum in the matrix coordinates of a particular triplet -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent.ParticularDual

open GeometricCoefficients Endoscopy.Parameter

variable {F : Type} [Field F] [NumberField F]

/-- The entire fixed set in the dual, before taking the identity component. -/
def fixed (X : Triplet F) : Set (ComplexGL X.base.L.n) :=
  {g | g ∈ X.base.L.dual ∧ X.dualTwist * g = g * X.dualTwist}

/-- The datum with left coefficient one. The matrix field `s` of a datum
contains the twist as well as its left coefficient. -/
structure Maximal (X : Triplet F) where
  D : X.Datum
  s_eq : D.datum.s = X.dualTwist
  cocycle_eq : D.cocycle = 1
  mem : ∀ (g : ComplexGL X.base.L.n) w, (g, w) ∈ D.datum.group ↔
    (g, w) ∈ X.base.L.group ∧ X.dualTwist * g = g * X.dualTwist
  dual : ∀ g : ComplexGL X.base.L.n, g ∈ D.datum.dual ↔ g ∈ X.base.L.dual ∧ X.dualTwist * g = g * X.dualTwist

/-- Triviality of the centralizer in the ambient adjoint dual. -/
def Maximal.Rigid {X : Triplet F} (M : Maximal X) : Prop :=
  ∀ g ∈ X.base.L.dual, (∀ h : ComplexGL X.base.L.n, h ∈ M.D.datum.dual → g * h = h * g) → g = 1

/-- Matrix assembly once connectedness of the pinned fixed group is known.
The specified continuous Weil section survives in the resulting datum. -/
def MaximalStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (X : Triplet F), X.a = 1 →
    (∃ n : ℕ, 0 < n ∧ X.dualTwist ^ n = 1) →
    ∀ σ : X.base.W →* ComplexGL X.base.L.n, Continuous σ →
      (∀ w, (σ w, w) ∈ X.base.L.group) → (∀ w, Commute X.dualTwist (σ w)) →
      IsConnected (fixed X) → ∃ M : Maximal X, ∀ w, (σ w, w) ∈ M.D.datum.group

end Langlands.Stabilization.Descent.ParticularDual
