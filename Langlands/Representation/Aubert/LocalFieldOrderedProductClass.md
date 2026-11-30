# The graded class of an ordered local-field product

`Langlands.Aubert.LocalFieldGraded.orderedProduct_class` computes, in the
exact graded induction ring `inductionRing T`, the class of an actual
normalized product of irreducible representations. Let `K` be an
`AllFieldBZ.LocalFieldPackage`, `T` a topological datum for it, `n > 0`, and
`B` a block shape of total rank `n`. Let `A i` be irreducible smooth complex
representations of `GL_{B.size i}(K)` at carrier universe `max uF uV`, and
suppose the normalized product induction of the family `A` along `B` has
finite length (the hypothesis `hI`). Then the homogeneous class of this
induced representation in rank `n` equals the ordered product
`∏ i, inclusion T (B.size i) [A i]` of the homogeneous classes of the
factors. In Zelevinsky's notation this is the identity
`[ρ₁ × ⋯ × ρ_r] = ρ₁ ⋯ ρ_r` in the ring `R = ⊕ R(G_n)`.

## Proof

Positive total rank forces `B.length ≠ 0`, so `B.length = k + 1` for some `k`.
The private theorem `class_of_positive_length` argues by induction on `k`.

- **One block.** `AllFieldBZ.LocalFieldPackage.TopologicalData.singleBlockNormalizedProductEquiv`
  identifies the normalized product with the unique factor pulled back
  along the entry-preserving reindexing `GeneralLinear.reindex (finCongr _)`
  for the equality `B.size i = n`
  (`GeneralLinear.BlockShape.singleBlock_size`).
  `inclusion_eq_of_rank_equiv` turns this equivalence into equality of
  homogeneous classes, and the product over the one-element index type
  is that single class.
- **At least two blocks.** Write `a` and `b` for the head and tail ranks.
  `AllFieldBZ.Derivative.OrderedCuspidalProductNondegeneracy.headTailBridge`
  is an isomorphism from the normalized product along `B` to the rank cast,
  along `a + b = n`, of the binary normalized product of the head factor and
  the normalized product of the remaining factors along `B.tailShape`.
  The head factor appears there through `SmoothRep.universeLift`. The tail
  product has finite length by
  `AllFieldBZ.Classification.irreducibleProductFiniteLength`. The private
  `class_of_rankCast_iso` removes the rank cast in the graded group.
  `multiplication_homogeneous` and `binaryProduct_objects` identify the
  class of the binary product with the ring product of the classes of its
  two inputs. `SmoothRep.universeLiftEquiv` shows that the lifted head factor
  has the class of the original one. The induction hypothesis computes
  the class of the tail product. The private `prod_split` splits the
  product over `Fin B.length` into the head factor times the product over
  the tail indices.

Finite length of all binary products comes from the published witness
`localFieldBinaryProductExactLength`, the same witness that defines the
multiplication of `inductionRing`.

## Dependencies

The transitive type and value closure of `orderedProduct_class` through
`Langlands` modules reaches 88 constants whose defining modules lie in the
classification trees `Langlands.Representation.Classification`,
`Langlands.AllField.Representation.Classification`,
`Langlands.AllFieldBZ.Representation.Classification` and
`Langlands.Representation.LanglandsClassification`. These are exactly the
88 such constants reached by `inductionRing`. They are listed, with the
method, in the [proof of Weyl invariance](General/LocalFieldMatrixInducedWeylProof.md).

## Source

The product is the multiplication of Zelevinsky, *Induced representations of
reductive p-adic groups II* (1980), §1.7, printed pp. 172–173
(`zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`). The
identity of the triple product with induction from the three-block Levi is
in the associativity part (a) of the proposition in §1.7. The notation
`ρ₁ × ⋯ × ρ_r` for induction from the block Levi is in §1.8, printed p. 174.
