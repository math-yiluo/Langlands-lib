# The order-two Hilbert norm-residue symbol is the quadratic Hilbert symbol

The module `Langlands.KTheory.HilbertNormResidueQuadraticProof` proves the
theorem

```
theorem hilbertNormResidue_quadratic : HilbertNormResidueQuadraticStatement
```

in the namespace `Langlands.KTheory`. Its type is exactly the proposition
`Langlands.KTheory.HilbertNormResidueQuadraticStatement` of the module
`Langlands.KTheory.HilbertNormResidueQuadraticStatement`.

## The result

Let `F : Type` be a nonarchimedean local field (`IsNonarchimedeanLocalField F`,
with any valuation relation and topology satisfying it) with
`NeZero (2 : F)`. Let `hζ : (primitiveRoots 2 F).Nonempty` and `a b : Fˣ`.
Then

```
((hilbertNormResidue hζ a b : Fˣ) : F) =
  ((Langlands.LocalClassField.hilbertSymbol F a b : ℤ) : F).
```

The left side is the arithmetic Hilbert norm-residue symbol of order two of
`Langlands.KTheory.HilbertNormResidue`: the arithmetic Artin automorphism of
`a` applied to a square root of `b`, divided by that root. The right side is
the quadratic Hilbert symbol of `Langlands.ClassFieldTheory.Local.HilbertSymbol`:
`1` when `a` is a square, and otherwise `1` or `-1` according as `b` is or is
not a norm from `F(√a) = QuadraticAlgebra F a 0`. The arguments are in the same
order on both sides. No hypothesis is added: the residue characteristic is
arbitrary, so residue characteristic two with `2 ≠ 0` in `F` is included.

## The proof

### Both symbols are trivial for the same pairs

The private lemma `quadratic_eq_one_iff` proves

```
hilbertNormResidue hζ a b = 1 ↔ hilbertSymbol F a b = 1.
```

It first rewrites the right side by the symmetry `hilbertSymbol_comm` to
`hilbertSymbol F b a = 1`, so that `b` becomes the argument whose square root
is adjoined on both sides. Then it distinguishes two cases.

**`b` is a square**, `b = r ^ 2` with `r ≠ 0`. Write `u` for the unit `r`.
The symbol is the bimultiplicative pairing `hilbertNormResiduePairing` of
`Langlands.KTheory.HilbertNormResiduePairing` evaluated at `a` and `b`. By
`map_pow` its value is the square of `hilbertNormResiduePairing hζ a u`, which
is `1` because that value lies in `rootsOfUnity 2 F`. On the other side,
`hilbertSymbol_eq_one_iff b a` reduces `hilbertSymbol F b a = 1` to the
existence of `x, y` with `x ^ 2 - b * y ^ 2 = a`, and
`exists_sq_sub_mul_sq_of_isSquare` gives such `x, y` because `b` is a nonzero
square. Both sides of the equivalence hold.

**`b` is not a square.** Let `E = QuadraticAlgebra F b 0` and `β = ω`, so
`β ^ 2 = b` in `E`. With the instance `Fact (¬ IsSquare (b : F))`, Mathlib
makes `E` a field and a quadratic extension of `F`. By `isQuadraticInvolution_quadraticAlgebraConj`, the
conjugation `x + y ω ↦ x - y ω` is a quadratic involution of `E` with respect
to `β`. This makes `E` a quadratic Galois extension of `F`. Its Galois group
has order `[E : F] = 2`, so it is cyclic and `E` is abelian over `F`.

The Kummer character `kummerCharacter hζ hβ : Gal(E/F) →* rootsOfUnity 2 F`
sends `σ` to `σ β / β` (`algebraMap_kummerCharacter`). It is injective: if
`σ β / β = τ β / β`, then `σ β = τ β` because `β ≠ 0`. Every element of `E` is
`x + y β` with `x, y ∈ F` (`IsQuadraticInvolution.exists_eq`), and both
automorphisms fix `F`, so `σ = τ`.

The theorem `hilbertNormResidue_eq_kummerCharacter` computes the symbol in any
finite abelian extension containing a square root of `b`. In `E` it gives

```
hilbertNormResidue hζ a b = kummerCharacter hζ hβ (arithmeticFiniteArtin F E a).
```

By injectivity, the symbol is `1` exactly when `arithmeticFiniteArtin F E a = 1`.
By `arithmeticFiniteArtin_eq_one_iff`, this holds exactly when `a` lies in
`normSubgroup F E`, the image of the norm map on units. The theorem
`normResidueSign_eq_hilbertSymbol`, applied to the quadratic involution and
`β * β = b`, gives `normResidueSign F E a = hilbertSymbol F b a`. By
`normResidueSign_eq_one_iff`, this sign is `1` exactly when `a` is in the range
of `Units.map (Algebra.norm F)`. This range is `normSubgroup F E` by definition,
so the two conditions coincide.

### From the triviality criterion to the equality

The theorem `hilbertNormResidue_quadratic` concludes as follows. The value
`hilbertNormResidue hζ a b` is a square root of unity, so in `F` it is `1` or
`-1` (`sq_eq_one_iff`).

- If it is `1`, then `quadratic_eq_one_iff` gives `hilbertSymbol F a b = 1`,
  and both sides are `1`.
- If it is `-1`, the quadratic symbol is `1` or `-1` by
  `hilbertSymbol_eq_one_or`. If it were `1`, then `quadratic_eq_one_iff`
  would make the arithmetic value `1`, so `-1 = 1` in `F` and
  `2 = 1 + 1 = -1 + 1 = 0`, contradicting `2 ≠ 0`. Hence the quadratic symbol
  is `-1`, and both sides are `-1`.

## Sources

John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
Studies 72 (1971), §15, Remark 15.10, printed p. 152 (PDF p. 154), defines the
`n`-th power norm-residue symbol as the pairing adjoint to the norm-residue
isomorphism of local class field theory composed with the Kummer
identification `σ ↦ (β ↦ σ(ⁿ√β)/ⁿ√β)`. Corollary 15.11 on the same page shows
that `{a, β}` is an `n`-th power in `K₂F` exactly when `a` is a norm from
`F[y]/(yⁿ − β)`. The proof above does not use `K₂`. It uses the norm criterion
for the symbol itself, which comes from local class field theory through
`arithmeticFiniteArtin_eq_one_iff`: for `n = 2` and nonsquare `b`, the symbol is
trivial exactly when `a` is a norm from `F(√b)`. This is the norm test that
defines the quadratic Hilbert symbol. The source ID is
`milnor-1971-introduction-algebraic-k-theory`; the retained file has SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.

The quadratic Hilbert symbol and its properties used here
(`hilbertSymbol_eq_one_iff`, `hilbertSymbol_comm`, `hilbertSymbol_eq_one_or`,
`normResidueSign_eq_hilbertSymbol`) are those of
`Langlands.ClassFieldTheory.Local.HilbertSymbol`. That module cites W. T. Gan,
S. S. Kudla and S. Takeda, *The Local Theta Correspondence* (book draft, 2025),
Appendix B.3, Proposition B.51 and Corollary B.52, p. 625.

## Dependencies

- `Langlands.KTheory.HilbertNormResidueQuadraticStatement`: the target
  proposition.
- `Langlands.KTheory.HilbertNormResiduePairing`: `hilbertNormResiduePairing`.
- `Langlands.KTheory.HilbertNormResidue`:
  `hilbertNormResidue_eq_kummerCharacter`.
- `Langlands.KTheory.KummerCharacter`: `kummerCharacter` and
  `algebraMap_kummerCharacter`.
- `Langlands.ClassFieldTheory.Local.Artin.FiniteArtin`:
  `arithmeticFiniteArtin_eq_one_iff`.
- `Langlands.ClassFieldTheory.Local.QuadraticNormIndex`:
  `normResidueSign_eq_one_iff`.
- `Langlands.ClassFieldTheory.Local.HilbertSymbol`: the theorems listed above
  and `isQuadraticInvolution_quadraticAlgebraConj`,
  `exists_sq_sub_mul_sq_of_isSquare`.
