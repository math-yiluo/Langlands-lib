# Irreducible subrepresentations of regrouped products of segment socles

`KPMultisegmentOrdering.IsSubrepresentationOfSocleProduct d ω X` means that `X`
embeds in some realization of the product of the segment socles in the order
`d` at central character `ω`.

## Regrouping

Let `C` be a block shape of positive rank and `e i` an enumeration whose total
degree is the size of block `i`. The enumeration `flatten C e` concatenates
these lists. The following results apply to the Kazhdan–Patterson covers
constructed from the Hilbert pairing.

- `exists_factors_of_isSubrepresentation_hilbertFamily` assumes
  `KPProductConstituentFactorsStatement`. If an irreducible `X` embeds in a
  product along `flatten C e` at `ω`, it embeds in the normalized induction
  along `C` of a metaplectic tensor product at `ω` of irreducible `Y i`. Each
  `Y i` is a subquotient of a product of the segment socles of `e i` for some
  block central character.
- `exists_isSocleProduct_flatten_of_isSubrepresentation_hilbertFamily` assumes
  `KPProductAssociativityStatement`. If each irreducible `Y i` embeds in a
  product of the segment socles of `e i`, the induction along `C` of a
  metaplectic tensor product of the `Y i` at `ω` embeds in a product along
  `flatten C e` at `ω`.

For the first result, choose the block products, and compare the resulting
segment factors with the factors of the given product. Coherence of segment
socles makes the factors weakly equivalent at each position. The metaplectic
tensor product therefore uses the chosen factors, and the factor statement
supplies the `Y i` and the embedding of `X`.

For the second result, an embedding gives each `Y i` the central character of
its block product. The scalar power values of the factors of the concatenation
multiply block by block. The central-character criterion then constructs a
metaplectic tensor product of all segment factors at `ω`. The embedding part of
the product associativity statement applies to the given block embeddings.

These lemmas give the successive regrouping steps for replacement of two
adjacent segments in the exhaustion argument. The constituent factor and
associativity statements use the product construction of Kaplan, Lapid, and
Zou, Proposition 5.2 (1) and (4), printed p. 1069. The adjacent-pair
argument has the same structure as Mínguez–Sécherre, *Représentations banales
de GL_m(D)*, §5.7, printed pp. 692–694.
