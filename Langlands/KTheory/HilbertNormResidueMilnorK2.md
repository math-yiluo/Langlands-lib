# The arithmetic Hilbert symbol as a Steinberg symbol and on Milnor K₂

The module `Langlands.KTheory.HilbertNormResidueMilnorK2` regards the
arithmetic Hilbert norm-residue symbol of a nonarchimedean local field as a
Steinberg symbol and defines the homomorphism it induces on symbolic Milnor
K₂. All declarations are in the namespace `Langlands.KTheory`.

## Setting

`F` is a nonarchimedean local field (`IsNonarchimedeanLocalField F`, with
`ValuativeRel F` and `TopologicalSpace F`), `n` is a natural number with
`NeZero n`, that is `n ≥ 1`, and `hζ : (primitiveRoots n F).Nonempty` says that
`F` contains a primitive `n`-th root of unity. There is no other hypothesis.
`rootsOfUnity n F` is the subgroup `μₙ(F)` of `Fˣ`.

The symbol `hilbertNormResidue hζ a b ∈ rootsOfUnity n F` of the module
`Langlands.KTheory.HilbertNormResidue` lets the arithmetic Artin automorphism of
`a` act on an `n`-th root of `b`. Two published results about it are used:

- `hilbertNormResiduePairing hζ : Fˣ →* Fˣ →* rootsOfUnity n F`
  (`Langlands.KTheory.HilbertNormResiduePairing`) is the symbol as a
  bimultiplicative pairing; its value at `a`, `b` is `hilbertNormResidue hζ a b`
  by definition;
- `hilbertNormResidue_steinberg`
  (`Langlands.KTheory.HilbertNormResidueSteinbergProof`) proves
  `HilbertNormResidueSteinbergStatement`: `hilbertNormResidue hζ a b = 1`
  whenever `a + b = 1` in `F`.

## Declarations

- `hilbertNormResidueSteinbergSymbol hζ : SteinbergSymbol F (rootsOfUnity n F)`
  is the Steinberg symbol (structure `SteinbergSymbol` of
  `Langlands.KTheory.MilnorK2`) whose underlying function is
  `hilbertNormResidue hζ`. Multiplicativity in the first variable is
  `map_mul` of the homomorphism `hilbertNormResiduePairing hζ`, evaluated at
  the second variable; multiplicativity in the second variable is `map_mul` of
  the homomorphism `hilbertNormResiduePairing hζ a`; the Steinberg relation is
  `hilbertNormResidue_steinberg hζ`, which needs no hypothesis beyond `hζ`.
- `hilbertNormResidueSteinbergSymbol_apply` (simp, by `rfl`): its value at
  `a`, `b` is `hilbertNormResidue hζ a b`.
- `MilnorK2.hilbertNormResidue hζ : MilnorK2 F →* rootsOfUnity n F` is
  `MilnorK2.lift (hilbertNormResidueSteinbergSymbol hζ)`, the homomorphism out
  of symbolic Milnor K₂ that Corollary 11.3 attaches to a Steinberg symbol.
- `MilnorK2.hilbertNormResidue_symbol` (simp): on the symbol
  `{a, b} = MilnorK2.symbol F a b` the homomorphism takes the value
  `hilbertNormResidue hζ a b`. It is `MilnorK2.lift_symbol`.

The module proves the value on symbols; the uniqueness half of Corollary 11.3
(a homomorphism out of `MilnorK2 F` is determined by its values on symbols) is
not stated here.

## The homomorphism and the extensions it relates

This module supplies only the homomorphism `K₂(F) → μₙ(F)`. An extension of a
group by `K₂(F)` and its push-out along this homomorphism, an extension by
`μₙ(F)`, are different objects, and the module constructs neither. The module
`Langlands.Covering.BrylinskiDeligne.TorusK2CoverPushout` takes the push-out of
the cover of a split torus by `MilnorK2 F` along `MilnorK2.lift s` for an
arbitrary Steinberg symbol `s`; with
`s = hilbertNormResidueSteinbergSymbol hζ` that homomorphism is
`MilnorK2.hilbertNormResidue hζ` by definition.

## Source

John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies
72 (1971), literature ID `milnor-1971-introduction-algebraic-k-theory`.

- Corollary 11.3, printed p. 94 (PDF p. 98): a bimultiplicative symbol
  `c` on `F*` with values in an abelian group `A` and `c(x, 1 − x) = 1`
  induces exactly one homomorphism `K₂F → A` carrying `{x, y}` to `c(x, y)`;
  such a `c` is called a Steinberg symbol. The same page names the `n`-th power
  norm residue symbol of a local field containing the `n`-th roots of unity as
  an example.
- Remark 15.10, printed p. 152 (PDF p. 154): the `n`-th power norm residue
  symbol of a local field, defined through Kummer theory and the norm residue
  isomorphism of local class field theory, and the Steinberg identity
  `(1 − β, β) = 1`.

The Library's symbol uses the arithmetic Artin map, the normalization fixed by
`Langlands.KTheory.hilbertNormResidue`; Milnor's remark does not fix a sign.
