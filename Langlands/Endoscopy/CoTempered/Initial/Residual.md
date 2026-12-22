# The residual representation in the odd case

For Deligne length one and odd Arthur length $2k+1$, `recordHnt` writes the extra multisegment of the highly non-tempered summand as two copies of each singleton of exponents $1,\ldots,k$. It computes doubled midpoints after applying the given map from cuspidal labels to Weil classes. `gaps_mono` checks that adjoining a length-one pair preserves every isolated class of positive even multiplicity.

`initialMove` applies `initialPeel` to these added singletons with the original multisegment `initialStandard` from Lemma 7.2.2(2) of AGIKMS. If the paired Jacquet calculation gives a single member with coefficient $2^k$, the constituent constructed by peeling must be that member. It therefore has the original tempered part as in Lemma 7.2.2(3), pp. 123–124.
