# Generators of the added test pairs

The ordinary transfer in Arthur's *A stable trace formula I*, §8,
(8.1), involves the bounded classes at the added places. To compare
two occurrences of this transfer, `AddedProductPairs` uses pairs of
tests on the source and auxiliary groups. This module gives a linear
reduction of that comparison and applies it to `UnipotentLinearRows`.

For an enlarged source, a possible image and an auxiliary presentation,
`PairFamily` specifies measured source orbitals and pairs indexed by a
type. The source functions must span a space containing the finite
Hecke space. Whenever the image is a product, evaluation at its added
stable factor must agree with evaluation of the auxiliary test at the
projected label. `PairFamily.added` takes the span of the **pairs**.
Its projection contains all finite source tests because the projection
is linear and its image contains each source generator. The evaluation
law extends by linearity. `PairFamily.move` transports this construction
across equality of the original place sets and the corresponding
presentations. It preserves the family of source tests.

Both constructions below use the presentations of the linear rows
on the zero input.

* `directGenerators` uses the same finite Hecke test on both sides.
  The equality follows from `diagonalPairs`, by injectivity of the
  product parametrization.
* `properGenerators` uses `finiteLift` for each family of local source
  tests. The source functions are the inserted products, so their span
  is the finite Hecke space by `insertedHecke_eq`. Each lifted pair
  belongs to `insertedPairs`, where `properPairs` gives the evaluation
  law. This uses a realized level transfer, local transfer and
  surjectivity on the source, product rows and toral images at both
  levels, inclusions of the finite tests, independence of the source
  orbitals, coverage on both sides and stable tensor compatibility on
  the auxiliary side. The auxiliary construction uses the dimension
  and principal statements appearing in `properRows`.

`Common.MovesGenerators` asks that each generator lift to a reference
pair preserving source orbital values under the given class bijection
and preserving the stable value after the two common pullbacks.
`moves_of_generators` takes linear combinations of the witnesses.
`sameValue_iff` expresses the stable condition as equality of two
linear evaluations. The reference transfer itself extends to the span
by `ReferenceRow.span`, with unchanged class bijection. This proves
`MovesPairs` for the two spans without any linear choice of the lifts.
