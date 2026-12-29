# Transport along the intermediate flags

This is an auxiliary construction for the normalized products in AGIKMS, Theorem 6.5.1, p. 114. It uses the left translation convention of `GenericIntertwining` and literal multiplication of representatives.

For successive lifts `a` and `c`, `FlagLiftProducts.join` has representative `c.rep * a.rep`. The transported inducing actions compose with this convention. `along` conjugates the given family of same-Levi operators by `a` and rewrites the inducing action by the specified equality at the intermediate vertex. The two translations cancel in the conjugation identity, by `Lift.left_comp_eq_conjFamily_comp`.

If `a.rep` belongs to the compact subgroup and the source family is meromorphic on a set containing both successive pullbacks, `along_meromorphic` proves meromorphicity on the pair needed for the second arrow. The first pullback transports to the intermediate parabolic. The pullback by `join` transports to the pullback by `c`. This identifies the two preimages required by `SameLeviFamily.MeromorphicOn.conj`.

`Arrow.tests_of_along` uses the conjugate family at the second source and multiplicativity on the three source flags to establish the two local tests. `Series.IntegralData.Entry.chamber` combines an initial integral comparison for a fixed family with its continuation and an entire left factor. The initial comparison and multiplicativity of the source family are hypotheses.
