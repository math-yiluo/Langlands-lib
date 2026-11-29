import Langlands.KTheory.HilbertNormResidue
import Langlands.ClassFieldTheory.Local.HilbertSymbol

/-!
# The order-two Hilbert norm-residue symbol and the quadratic norm test

`HilbertNormResidueQuadraticStatement` compares, for a nonarchimedean local
field `F` with `2 ≠ 0`, the arithmetic Hilbert norm-residue pairing
`hilbertNormResidue` of order two (Milnor, *Introduction to Algebraic
K-Theory* (1971), Remark 15.10, p. 152) with the quadratic Hilbert symbol
`Langlands.LocalClassField.hilbertSymbol`, defined by the norm test for
`F(√a)`. The arguments are in the same order on both sides, and both values
are compared in `F`. This file states the comparison and does not prove it.
-/

namespace Langlands.KTheory

/-- For a nonarchimedean local field `F` with `2 ≠ 0` and units `a` and `b`,
the order-two arithmetic Hilbert norm-residue symbol `hilbertNormResidue hζ a b`
(the arithmetic Artin automorphism of `a` acting on a square root of `b`)
equals, as an element of `F`, the sign `hilbertSymbol F a b` of the quadratic
norm test. -/
def HilbertNormResidueQuadraticStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [NeZero (2 : F)]
    (hζ : (primitiveRoots 2 F).Nonempty) (a b : Fˣ),
    ((hilbertNormResidue hζ a b : Fˣ) : F) =
      ((Langlands.LocalClassField.hilbertSymbol F a b : ℤ) : F)

end Langlands.KTheory
