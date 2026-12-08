# Quotients of regrouped products of segment heads

Let `C` be a block shape of positive rank and let `e i` enumerate segments
whose total degree equals the size of block `i`. The enumeration
`flatten C e` concatenates these lists. The predicate `IsCosocleBlockFactor`
says that a representation is an irreducible subquotient of an ordered
product of the heads in a given enumeration, for some block central
character.

For the Kazhdan–Patterson covers constructed from the Hilbert pairing, the
module proves the following results.

- `exists_factors_of_isQuotient_hilbertFamily` assumes
  `KPProductConstituentFactorsStatement`. If an irreducible `X` is a quotient
  of the head product along `flatten C e` at `ω`, it is a quotient of
  normalized induction along `C` of a metaplectic tensor product at `ω` of
  factors `Y i`, each satisfying `(e i).IsCosocleBlockFactor (Y i)`.
  The proof chooses products on the individual blocks. Coherence of the
  segment heads identifies their factors up to weak equivalence with the
  factors in the given flattened product. The quotient clause of the
  constituent factor statement then provides `Y i` and the surjection onto
  `X`.
- `exists_isCosocleProduct_flatten_of_isQuotient_hilbertFamily` assumes
  `KPProductAssociativityStatement`. If each irreducible `Y i` is a quotient
  of a head product along `e i`, normalized induction along `C` of a
  metaplectic tensor product of the `Y i` at `ω` is a quotient of a head
  product along `flatten C e` at `ω`. Each surjection gives its target the
  central character of its block product. Multiplying the scalar power
  values block by block gives the central-character criterion for a tensor
  product of the concatenated factors at `ω`. The quotient clause of
  associativity then gives the surjection from the flattened induction.

The constituent factor and associativity statements use the product
construction of Kaplan, Lapid, and Zou, *Classification of irreducible
representations of metaplectic covers of the general linear group over a
non-archimedean local field*, Proposition 5.2 (1) and (4), printed p. 1069.
Regrouping around an adjacent pair follows the exhaustion argument of Mínguez and Sécherre,
*Représentations banales de GL_m(D)*, §5.7, printed pp. 692–694.
