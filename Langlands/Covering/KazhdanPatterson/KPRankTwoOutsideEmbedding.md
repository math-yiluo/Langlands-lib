# Principal-series parameters at finite places of the rank-two cover

`KPTraceCoverData.HasCofiniteOutsideParameters` concerns a degree $n$ cover of rank two with determinant twist zero and a finite invariant measure on its automorphic quotient. For each discrete genuine automorphic summand $Y$, it requires `KPOutsidePrincipalEmbedding` for some pair of nonzero complex parameters at all but finitely many finite places. The exceptional set can depend on $Y$.

This is the local occurrence condition from `KPRankTwoSelbergComparison` applied to an individual summand. The proof uses the following local and global representation results.

* `exists_normalized_twisted_level` transfers the normalized integral lift of `KPFinitePlaceIntegralComparison` to the twisted coordinates used for the adelic embedding. The two cocycles have identical values. After identifying them, the coordinate equivalence fixes both entries of an extension element, so it preserves the entire lift. The resulting range is the image of the adelic lifted level. The diagonal pairing follows from `kpFinitePlaceLocalCocycle_diagonal`.
* `outsidePrincipalEmbedding_of_spherical` works at a single place with a specified normalized splitting. The local irreducible smooth model is genuine by `kpTraceIsotypic`. From a nonzero fixed vector, `exists_rankTwo_spherical_embedding` gives an embedding in a normalized principal series. Its coordinate power characters are the uniformizer values raised to the respective valuations. The splitting has the required topology by `isHomeomorph_twisted`.
* `eventually_outsidePrincipalEmbedding` uses `kpDiscreteSphericalComponent` to select tame places where each isotypic local model has such a fixed vector. At each of these places `kpDiscreteFiniteComponent` gives an irreducible admissible isotypic model for the transported splitting. Applying the single-place result gives the parameters.

The cofinite assertion alone does not provide a common exceptional set for a family of summands or a comparison of spectral traces.
