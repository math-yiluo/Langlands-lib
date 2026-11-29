import Langlands.KTheory.HilbertNormResidue

/-!
# The Steinberg identity for the arithmetic Hilbert symbol

This file states, and does not prove, that the arithmetic Hilbert norm-residue
symbol `hilbertNormResidue` of a nonarchimedean local field is trivial on every
pair of units that sum to one: Milnor, *Introduction to Algebraic K-Theory*
(1971), Remark 15.10, printed p. 152, the identity `(1 - β, β) = 1`
(`milnor-1971-introduction-algebraic-k-theory`).
-/

namespace Langlands.KTheory

universe u

/-- Two units that sum to one pair trivially under the arithmetic
Hilbert norm-residue symbol: the arithmetic Artin automorphism of `a` fixes
every `n`-th root of `b` whenever `a + b = 1`. -/
def HilbertNormResidueSteinbergStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) (a b : Fˣ),
    (a : F) + (b : F) = 1 → hilbertNormResidue hζ a b = 1

end Langlands.KTheory
