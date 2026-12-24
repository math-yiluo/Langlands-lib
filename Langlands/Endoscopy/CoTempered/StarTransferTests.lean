import Langlands.Endoscopy.Packet.DividedTransfer
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Ordinary bilinear transfer from matched tests -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet
open scoped Classical
universe u v w b

/-- Test evaluations on the ordinary spectrum and on two stable factors.
Interpolation uses a fixed finite-dimensional space for each pair of inputs.
Descent need only be realized simultaneously on finite sets. -/
structure StarTransferTests {X : Type u} {Y : Type v} {W : Type w}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    (F : Module.End ℂ X) (G : Module.End ℂ Y) (J : Module.End ℂ W) where
  R : Type b
  eval : R → W →ₗ[ℂ] ℂ
  pair : R → X →ₗ[ℂ] Y →ₗ[ℂ] ℂ
  separates : ∀ w, (∀ j, eval j w = 0) → w = 0
  interpolate : ∀ x y, ∃ V : Submodule ℂ W, FiniteDimensional ℂ V ∧
    ∀ s : Finset R, ∃ a ∈ V, ∀ j ∈ s, eval j a = pair j x y
  descent : ∀ j (s : Finset W) (t : Finset (X × Y)),
    ∃ (n : ℕ) (q : Fin n → R) (c : Fin n → ℂ),
      (∀ a ∈ s, eval j (J a) = ∑ l, c l * eval (q l) a) ∧
      ∀ p ∈ t, pair j (F p.1) p.2 + pair j p.1 (G p.2) = ∑ l, c l * pair (q l) p.1 p.2

/-- Simultaneous realization and compatibility with the ordinary Jacquet operator. -/
def StarTransferTestsStatement : Prop :=
  ∀ {X : Type u} {Y : Type v} {W : Type w}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    {F : Module.End ℂ X} {G : Module.End ℂ Y} {J : Module.End ℂ W}
    (A : StarTransferTests.{u,v,w,b} F G J),
    ∃ T : X →ₗ[ℂ] Y →ₗ[ℂ] W, DividedTransfer.Compatible F G J T ∧
      ∀ x y j, A.eval j (T x y) = A.pair j x y

end Langlands.Endoscopy.CoTempered
