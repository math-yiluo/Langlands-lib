# Integral realization in the regular isogeny class

`markedFrameRealization` proves `MarkedFrameRealizationStatement`. The proof assembles the two local constructions in the same rational marking, following the realization direction of Kottwitz, *Points on Some Shimura Varieties over Finite Fields* (1992), §16, pp. 429–434.

## Construction before restriction to the fibre

`exists_markedPoint` starts from the crystalline coordinate of the given pair. Its position condition is precisely the test double coset required by `markedTupleRealization`. This supplies a prime-local tuple, its Frobenius twist and a marking with the shifted lattice equation. The away fixedness condition lets `MarkedTuple.exists_levelIso` equip that same tuple with a source level and an isomorphism between the two translated levels over geometric Frobenius. The underlying tuple isomorphism is the given twist, and the source orbit is the one specified by the inverse away coordinate.

`exists_traitVirtualTuple_iso` gives a correspondence fixed point together with an isomorphism from its chosen representative to the constructed tuple with level. Forgetting level in the commutative square gives `tuple_square`. Precompose the marking with the change of representative. The recovery lemmas in `HarrisKottwitzMarkedRecovery` give equivariance from this square, multiply the rational polarization factor by the scalar of the change of representative, and transport the source orbit and integral lattice test. This produces a `MarkedFixedPoint`.

## Identification of the index

Specialize to the primitive finite source and its chosen coherent dual. `MarkedFixedPoint.inClass` uses the three conjugacy comparisons to put the point in the prescribed regular fibre and its marking to witness isogeny to the reference datum. `MarkedFixedPoint.frame` retains both coordinate equations for this same point.
