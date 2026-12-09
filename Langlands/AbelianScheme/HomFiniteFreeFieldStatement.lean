import Langlands.AbelianScheme.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-! # Finite freeness of Hom over a field -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The integral Hom group of two abelian schemes over a field is finite free over ℤ. -/
def HomFiniteFreeFieldStatement : Prop :=
  ∀ (k : Type u) [Field k] (A B : AbelianScheme (Spec (CommRingCat.of k))),
    Module.Free ℤ (A ⟶ B) ∧ Module.Finite ℤ (A ⟶ B)

end Langlands.AbelianScheme
