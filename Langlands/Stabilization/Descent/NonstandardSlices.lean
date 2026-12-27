import Langlands.Stabilization.Descent.NonstandardExponential
import Langlands.Stabilization.Descent.NonstandardRealization

/-! # Local slices of the global unipotent coefficient -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.SimultaneousTransfer Module Function
open scoped TensorProduct Local Classical

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A : Pinned F} {P : Pins V} {U : Ordinary.{u} A V}

/-- Orbital forms in fixed local Haar coordinates. -/
structure Rows {v : Place F} (p : LocalPin v) where
  Index : Type
  form : Index → tests p →ₗ[ℂ] ℂ

abbrev Rows.space {v : Place F} {p : LocalPin v} (r : Rows p) : Tests.{0,0} where
  Test := tests p
  haar := { Line := ℂ, coord := LinearEquiv.refl _ _ }
  Index := r.Index
  orbital := r.form

variable (R : ∀ v, Rows (P v))

abbrev spaces := fun v => (R v).space
abbrev nilSpaces := fun v => nilDual (A := P v) (R v).space.classOf
abbrev NilTensor := ⨂[ℂ] v, ↥(nilSpaces R v)

/-- All slices at one place lie in a single finite-dimensional space
of functionals on that place's quotient. -/
def FiniteSlices (H : TestFamily P → ℂ) : Prop :=
  ∀ v, ∃ W : Submodule ℂ (Dual ℂ (R v).space.Q), FiniteDimensional ℂ W ∧
    ∀ f : TestFamily P, ∃ d ∈ W, ∀ t, H (update f v t) = d ((R v).space.classOf t)

def Chart.Realizes (C : Chart U P) (dg : Measures P) (x : NilTensor R) : Prop :=
  ∀ f φ, C.Extends f φ → productEvaluation (spaces R) (nilSpaces R) f x = C.value dg φ

/-- For the descended form, nilpotence of the tensor factors follows from
the germ support property once the stable slices are finite-dimensional. -/
def NonstandardSlicesStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A : Pinned F) (V : Finset (Place F))
    (U : Ordinary.{u} A V) (P : Pins V) (C : Chart U P) (dg : Measures P)
    (R : ∀ v, Rows (P v)), C.GermConditions →
    ((∀ H, C.Represents dg H → FiniteSlices R H) ↔
      ∃! x : NilTensor R, C.Realizes R dg x)

end Langlands.Stabilization.Descent.Nonstandard
