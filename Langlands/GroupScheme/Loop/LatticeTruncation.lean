import Langlands.GroupScheme.Loop.Lattice
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Truncating bounded disc submodules -/

noncomputable section

open Matrix

universe u

namespace Langlands.GroupScheme.Loop

/-- Multiplication by the parameter in the window from `-N` through `N - 1`. -/
def Lattice.shift (r N : ℕ) (A : Type u) [CommRing A] : Matrix (Lattice.Index r N)
    (Lattice.Index r N) A :=
  Matrix.of fun i j => if i.1.val = j.1.val + 1 ∧ i.2 = j.2 then 1 else 0

open Langlands.GroupScheme.Loop.Lattice

/-- Truncation identifies bounded disc submodules with shift-stable submodules,
commutes with extension of coefficients, and detects the previous bound. -/
def LatticeTruncationStatement : Prop :=
  ∀ {r N : ℕ} {A : Type u} [CommRing A],
    (∀ L : DiscSubmodule r A, HasBounds N L →
      ∀ x ∈ truncate N L, shift r N A *ᵥ x ∈ truncate N L) ∧
    (∀ U : Submodule A (Index r N → A), (∀ x ∈ U, shift r N A *ᵥ x ∈ U) →
      ∃! L : DiscSubmodule r A, HasBounds N L ∧ truncate N L = U) ∧
    (∀ {B : Type u} [CommRing B] (f : A →+* B) (L : DiscSubmodule r A), HasBounds N L →
      HasBounds N (Lattice.extend f L) ∧ truncate N (Lattice.extend f L) =
        Submodule.span B ((fun x => f ∘ x) '' (truncate N L : Set (Index r N → A)))) ∧
    (∀ L : DiscSubmodule r A, HasBounds (N + 1) L →
      (HasBounds N L ↔
        Submodule.span A ((fun i => Pi.single i (1 : A)) ''
          {i : Index r (N + 1) | i.1.val = N + N + 1}) ≤ truncate (N + 1) L ∧
        truncate (N + 1) L ≤ Submodule.span A ((fun i => Pi.single i (1 : A)) ''
          {i : Index r (N + 1) | i.1.val ≠ 0})))

end Langlands.GroupScheme.Loop
