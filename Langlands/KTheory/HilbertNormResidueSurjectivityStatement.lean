import Langlands.KTheory.HilbertNormResidue

/-!
# Surjectivity of the arithmetic Hilbert symbol at a uniformizer
-/

namespace Langlands.KTheory

open Langlands.ClassFieldTheory.Local

universe u

/-- Fixing the second entry to be a uniformizer, the arithmetic Hilbert symbol
in the first entry takes every value in the group of `n`-th roots of unity. -/
def HilbertNormResidueSurjectivityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) (π : Fˣ),
    normalizedUnitOrder F (.ofMul π) = 1 →
      Function.Surjective (fun a : Fˣ => hilbertNormResidue hζ a π)

end Langlands.KTheory
