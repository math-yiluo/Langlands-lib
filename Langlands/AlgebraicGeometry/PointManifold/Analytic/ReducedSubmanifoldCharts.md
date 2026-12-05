# Affine charts of the reduced closed subscheme

The affine sections of the vanishing ideal of a closed set are exactly the sections whose principal open misses that closed set. `mem_vanishingIdeal_iff_coordValue_eq_zero` tests this via complex points. A nonempty intersection of a principal open with the closed set contains a closed point by the Jacobson property, and such a point comes from a rational point over \(\mathbb C\).

`exists_smoothOpenImmersion_of_affine_quotient` uses the affine cover of the closed subscheme. The quotient of the coordinate ring of the open subscheme identifies with the quotient of the ring of sections over the ambient open. The localization of this quotient maps by an open immersion, with image containing each point of the subscheme where the denominator is nonzero. Its structure morphism is the spectrum of its \(\mathbb C\)-algebra map, so standard smoothness of the algebra gives smoothness of the open immersion's source over \(\mathbb C\), with the prescribed relative dimension.

The proof of `reducedSubmanifoldSmooth` applies these lemmas to construct smooth
open neighborhoods of the closed points of the reduced subscheme.
