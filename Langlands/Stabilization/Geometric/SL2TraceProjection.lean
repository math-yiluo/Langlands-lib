import Langlands.HarmonicAnalysis.Distribution.Subspace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! # Separation of the two central unipotent fibres of `SL₂` at a finite place -/

open scoped MatrixGroups
open Langlands.HarmonicAnalysis

universe u

namespace Langlands.Stabilization.Geometric

/-- A trace projection on Schwartz–Bruhat tests separates the two distributions even
after imposing a support restriction and vanishing against trace-fibre distributions. -/
def SL2TraceProjectionStatement (F : Type u) [NormedField F] [CharZero F]
    [IsUltrametricDist F] : Prop :=
  let G := SL(2, F)
  let plus := {x : G | IsNilpotent (x.val - 1)}
  let minus := {x : G | IsNilpotent (x.val + 1)}
  ∃ P : Module.End ℂ (SchwartzBruhat G),
    (∀ (f : SchwartzBruhat G) (x : G),
      P f x = if ‖x.val.trace - 2‖ < ‖(4 : F)‖ then f x else 0) ∧
    P * P = P ∧
    (∀ (t : F) (D : Distribution G),
      D ∈ Distribution.supportedOn {x : G | x.val.trace = t} →
      D.comp P = if ‖t - 2‖ < ‖(4 : F)‖ then D else 0) ∧
    (∀ D ∈ Distribution.supportedOn plus, D.comp P = D) ∧
    (∀ D ∈ Distribution.supportedOn minus, D.comp P = 0) ∧
    ∀ (U : Set G) (B : Set (Distribution G)),
      (∀ T ∈ B, ∃ t : F, T ∈ Distribution.supportedOn {x : G | x.val.trace = t}) →
      let tests := {f : SchwartzBruhat G | tsupport (f : G → ℂ) ⊆ U ∧ ∀ T ∈ B, T f = 0}
      ∀ D ∈ Distribution.supportedOn plus, ∀ E ∈ Distribution.supportedOn minus,
        (∀ f ∈ tests, D f + E f = 0) → ∀ f ∈ tests, D f = 0 ∧ E f = 0

end Langlands.Stabilization.Geometric
