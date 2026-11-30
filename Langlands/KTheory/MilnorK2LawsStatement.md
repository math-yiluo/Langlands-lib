# Statement: sign laws of Steinberg symbols, universal property and functoriality of symbolic Milnor K₂

The module `Langlands.KTheory.MilnorK2LawsStatement` defines the proposition
`Langlands.KTheory.MilnorK2LawsStatement`, the elementary laws that follow
from the definitions of `Langlands.KTheory.MilnorK2` (Steinberg symbols, the
group `MilnorK2 F`, its canonical symbol `MilnorK2.symbol F` and
`MilnorK2.lift`) and `Langlands.KTheory.MilnorK2Map` (the change of field
`MilnorK2.map`). The file states these laws and does not prove them.

## Setting

A `SteinbergSymbol F A`, for a field `F` and a commutative group `A`, is a map
`s : Fˣ → Fˣ → A` that is multiplicative in each variable and satisfies
`s a b = 1` whenever `a + b = 1` in `F`. `MilnorK2 F` is the quotient of the
tensor square over `ℤ` of the unit group of `F` by the span of the tensors
`a ⊗ b` with `a + b = 1`, written multiplicatively; `{a, b}` denotes
`MilnorK2.symbol F a b`, the image of `a ⊗ b`. `MilnorK2.lift s` is the
homomorphism `MilnorK2 F →* A` induced by `s`, and `MilnorK2.map f`, for a
field homomorphism `f : F →+* G`, is the lift of the Steinberg symbol
`(a, b) ↦ {f a, f b}` on `F` with values in `MilnorK2 G` (with `f` acting on
units through `Units.map`).

## The statement

The proposition has four universe parameters: `F : Type u` for the field,
`A : Type v` for the coefficient group, and `G : Type w`, `H : Type x` for the
target fields of the functoriality clause. There is no hypothesis on the
characteristic or the size of any field. It is the conjunction of eight
clauses, each universally quantified over the fields, the commutative group,
the symbol, the units and the homomorphisms that occur in it:

1. `s a (-a) = 1` for every `s : SteinbergSymbol F A` and unit `a : Fˣ`.
2. `s a b * s b a = 1` for all units `a, b` (skew symmetry).
3. `s b a = (s a b)⁻¹` for all units `a, b` (skew symmetry in the second form).
4. For `f g : MilnorK2 F →* A`, if `f {a, b} = g {a, b}` for all units `a, b`,
   then `f = g`.
5. For `s : SteinbergSymbol F A` and `f : MilnorK2 F →* A`, if
   `f {a, b} = s a b` for all units `a, b`, then `f = MilnorK2.lift s`.
6. For every `s : SteinbergSymbol F A` there is exactly one
   `f : MilnorK2 F →* A` with `f {a, b} = s a b` for all units `a, b`.
7. `MilnorK2.map (RingHom.id F) = MonoidHom.id (MilnorK2 F)`.
8. For field homomorphisms `f : F →+* G` and `g : G →+* H`,
   `MilnorK2.map (g.comp f) = (MilnorK2.map g).comp (MilnorK2.map f)`.

## Correspondence with the source

Milnor, §11, calls a bimultiplicative map `c : F* × F* → A` with
`c(x, 1 - x) = 1` a Steinberg symbol (printed p. 94); this is
`SteinbergSymbol F A`, whose relation `s a b = 1` for `a + b = 1` is the same
condition with `b = 1 - a`.

- Clauses 1–3 are the identities `c(x, -x) = 1` and skew symmetry
  `c(x, y) = c(y, x)⁻¹` that Milnor states after Corollary 11.3 and derives
  from the defining relations (printed pp. 94–95).
- Clauses 4–6 are Corollary 11.3 (printed p. 94): a Steinberg symbol with
  values in `A` is induced by one and only one homomorphism `K₂F → A` carrying
  `{x, y}` to `c(x, y)`. Milnor obtains it from Matsumoto's presentation of
  `K₂F` (Theorem 11.1, printed p. 93). Here `MilnorK2 F` is by definition the
  group of that presentation, so the clauses are the universal property of the
  presented group: clause 6 is Corollary 11.3, clause 4 its uniqueness part
  and clause 5 its uniqueness part applied to `MilnorK2.lift s`.
- Clauses 7–8, functoriality of the change of field, are not stated on these
  pages. They follow from the uniqueness in Corollary 11.3, since both sides
  of each equation take `{a, b}` to the same symbol.

## Scope

`MilnorK2 F` is the group defined by the symbol presentation. Neither the
statement nor its module compares it with K₂ defined through the Steinberg
group of `F` (Matsumoto's theorem, Milnor's Theorem 11.1).

## Source

John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
Studies 72 (1971), §11: Theorem 11.1 (printed p. 93, PDF p. 97 of the retained
scan), Corollary 11.3 and the definition of a Steinberg symbol (printed p. 94,
PDF p. 98), and the identities `c(x, -x) = 1` and `c(x, y) = c(y, x)⁻¹`
(printed pp. 94–95, PDF pp. 98–99). Literature ID
`milnor-1971-introduction-algebraic-k-theory`, SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
