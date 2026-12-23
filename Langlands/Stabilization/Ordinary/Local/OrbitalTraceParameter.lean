import Langlands.Endoscopy.Global.LocalOrbital

/-! # Semisimple parameters from matrix traces on the local group -/

noncomputable section
open CategoryTheory Langlands.Stabilization.Geometric Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- Simultaneous values of a family of trace characters. -/
def orbitalTraces {K : Type} [Field K] [CharZero K] (C : Component K) {J : Type s} (n : J → ℕ)
    (ρ : ∀ j, MatrixRepresentation C.G (Fin (n j))) (x : C.points) : J → K :=
  fun j => Matrix.trace ((ρ j).rationalMatrix x : Matrix (Fin (n j)) (Fin (n j)) K)

/-- A continuous parameter constant on geometric conjugacy classes and
unchanged on passing to the semisimple part. Translations in the common
kernel also preserve this parameter. -/
def OrbitalTraceParameterStatement : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]
    (C : Component K) (J : Type s) (n : J → ℕ)
    (ρ : ∀ j, MatrixRepresentation C.G (Fin (n j))),
    let p := orbitalTraces C n ρ
    Continuous p ∧
    (∀ x y, geometricConjugate (Iso.refl C.G) x y → p y = p x) ∧
    (∀ x s, C.HasSemisimplePart x s → p x = p s) ∧
    (∀ x y, p (y⁻¹ * x * y) = p x) ∧
    (∀ z, (∀ j, (ρ j).rationalMatrix z = 1) → ∀ x, p (z * x) = p x)

end Langlands.Stabilization.Ordinary.Local
