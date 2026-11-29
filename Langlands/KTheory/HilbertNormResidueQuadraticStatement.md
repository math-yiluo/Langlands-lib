# The order-two Hilbert norm-residue symbol and the quadratic norm test

The module `Langlands.KTheory.HilbertNormResidueQuadraticStatement` defines
the proposition `HilbertNormResidueQuadraticStatement`. It states that the
arithmetic Hilbert norm-residue symbol of order two agrees with the quadratic
Hilbert symbol given by the norm test. The file states this comparison and
does not prove it.

## Statement

Let `F : Type` be a nonarchimedean local field (`IsNonarchimedeanLocalField F`)
with `NeZero (2 : F)`, that is, of characteristic different from two. Let
`hζ : (primitiveRoots 2 F).Nonempty`, and let `a b : Fˣ`. Then

```
((hilbertNormResidue hζ a b : Fˣ) : F) =
  ((Langlands.LocalClassField.hilbertSymbol F a b : ℤ) : F).
```

- The left side is the pairing `hilbertNormResidue` of the module
  `Langlands.KTheory.HilbertNormResidue` for `n = 2`. Its value in
  `rootsOfUnity 2 F` is `σ(β) / β`. Here `β` is a square root of `b` in the
  radical splitting field `R` of `X ^ 2 - b`, and `σ = arithmeticFiniteArtin F R a`
  is the arithmetic Artin automorphism of `a`. The value is mapped to `F`
  through `Fˣ`.
- The right side is the quadratic Hilbert symbol `hilbertSymbol F a b` of the
  module `Langlands.ClassFieldTheory.Local.HilbertSymbol`, with values in `ℤˣ`.
  It is `1` when `a` is a square. Otherwise it is the quadratic norm character
  `normResidueSign F (QuadraticAlgebra F a 0)` of
  `F(√a) = QuadraticAlgebra F a 0`, evaluated at `b`. This character is `1` on
  the norms and `-1` elsewhere. The value is mapped to `F` through `ℤ`.
- The two sides take the arguments in the same order, `a` and then `b`.

## Scope

- The hypothesis `hζ` holds for every field with `2 ≠ 0`, because `-1` is a
  primitive square root of unity there (Mathlib's `IsPrimitiveRoot.neg_one`,
  applied with `ringChar F`). It is a proposition, so the value of
  `hilbertNormResidue hζ a b` does not depend on the proof. Quantifying over
  `hζ` therefore adds no restriction.
- The comparison in `F` loses no information. Both values are `1` or `-1`, and
  `1 ≠ -1` in `F` because `2 ≠ 0`. The statement therefore says that the two
  symbols have the same sign for every pair of units.
- The field is quantified over `Type`, the universe of `hilbertSymbol`. The
  pairing `hilbertNormResidue` is universe-polymorphic and is used at this
  universe.

## Origin

Milnor, *Introduction to Algebraic K-Theory* (1971), Remark 15.10, printed
p. 152 (PDF p. 154), gives the usual `n`-th power norm-residue symbol. Let `K`
be the extension of `F` obtained by adjoining the `n`-th roots of all elements
of `F*`. Kummer theory identifies the Galois group of `K/F` with
`Hom(F*, μₙ)`, by sending `σ` to `β ↦ σ(ⁿ√β)/ⁿ√β`. The symbol is the pairing
adjoint to the norm-residue isomorphism of local class field theory composed
with this identification. The definition `hilbertNormResidue` follows that
normalization. Corollary 15.11 on the same page relates the symbol to norms
from `F[y]/(yⁿ − β)`.

This statement specializes the remark to `n = 2` and compares it with the norm
condition for quadratic extensions. Local reciprocity identifies the norm
subgroup of `R = F(√b)` with the kernel of the Artin map. So the left side is
`1` exactly when `a` is a norm from `F(√b)`, including the case where `b` is a
square and `R = F`. By `hilbertSymbol_eq_one_iff` and the symmetry
`hilbertSymbol_comm`, the right side is `1` exactly when `a` is a value of
`x ^ 2 - b * y ^ 2`. This happens exactly when `b` is a square or `a` is a norm
from `F(√b)`. Both symbols take only the values `1` and `-1`. This is the
intended route of a proof, and the file contains no proof.

The source ID is `milnor-1971-introduction-algebraic-k-theory`. The retained
file has SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.

## Dependencies

`Langlands.KTheory.HilbertNormResidue` provides `hilbertNormResidue`.
`Langlands.ClassFieldTheory.Local.HilbertSymbol` provides
`Langlands.LocalClassField.hilbertSymbol`.
