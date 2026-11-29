# Change of field for symbolic Milnor K₂

The module `Langlands.KTheory.MilnorK2Map` defines the homomorphism of symbolic
Milnor K₂ groups induced by a field homomorphism. It builds on the module
`Langlands.KTheory.MilnorK2`: the group `MilnorK2 F`, the canonical symbol
`MilnorK2.symbol F` and the homomorphism `MilnorK2.lift s` induced by a
Steinberg symbol `s`. All declarations are in the namespace
`Langlands.KTheory`.

## Setting

The fields `F : Type u` and `G : Type v` have independent universe parameters, and
the coefficient group `A : Type w` of a Steinberg symbol has a third one. There is
no hypothesis on the characteristic or the size of either field. A field
homomorphism is a ring homomorphism `f : F →+* G`. It acts on units through
`Units.map (f : F →* G) : Fˣ →* Gˣ`, whose value on a unit `a` has underlying
element `f a` in `G` (Mathlib's `Units.coe_map`). Below, `Units.map f` abbreviates
`Units.map (f : F →* G)`.

## Pulling back Steinberg symbols

`SteinbergSymbol.comap f s` is the Steinberg symbol on `F` obtained from a
Steinberg symbol `s` on `G` with values in `A`. It sends units `a, b` of `F` to
`s (Units.map f a) (Units.map f b)`, as recorded by the `simp` lemma
`SteinbergSymbol.comap_apply`. It is bimultiplicative because `Units.map f` is a
group homomorphism and `s` is bimultiplicative. It satisfies the Steinberg
relation because `a + b = 1` in `F` implies `f a + f b = f (a + b) = f 1 = 1`
in `G`.

## The induced homomorphism

`MilnorK2.map f : MilnorK2 F →* MilnorK2 G` is defined as
`MilnorK2.lift ((MilnorK2.symbol G).comap f)`. It is the homomorphism induced
by the Steinberg symbol `(a, b) ↦ {f a, f b}` on `F`, where `{x, y}` denotes the
canonical symbol of `G`.

`MilnorK2.map_symbol` is the generator rule: for all units `a, b` of `F`,

```
MilnorK2.map f (MilnorK2.symbol F a b)
  = MilnorK2.symbol G (Units.map (f : F →* G) a) (Units.map (f : F →* G) b),
```

that is, `{a, b} ↦ {f a, f b}`. It holds by definition, through
`MilnorK2.lift_symbol`. It is a `simp` lemma.

This module does not prove that the symbols generate `MilnorK2 F`, that a
homomorphism out of `MilnorK2 F` is determined by its values on symbols, or that
`MilnorK2.map` preserves identities and composition.

## Source and derivation

John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies
72 (1971). Theorem 11.1 (printed p. 93, PDF p. 97) presents K₂ of a field by the
generators `{x, y}` and the Steinberg and bimultiplicativity relations.
Corollary 11.3 (printed p. 94, PDF p. 98) gives the homomorphism out of K₂
attached to a Steinberg symbol. Milnor does not single out the change-of-field
map on these pages. It is the homomorphism that Corollary 11.3 attaches to the
Steinberg symbol `(x, y) ↦ {f x, f y}`, and this module defines it in the
same way.
Literature ID `milnor-1971-introduction-algebraic-k-theory`.
SHA-256 `cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
