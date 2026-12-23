# Invertibility of the Aubert face comparison from lengths on irreducibles

The functors `aubertFaceSource` and `aubertFaceTarget` are $D_M r_Q$ and $r_{P_K}D_G$ respectively. Both take values in smooth representations of the Levi scheme points via pullback. This module gives a length reduction for the Jacquet side of AGIKMS v3, Theorem B.2.3(5), pp. 158–159.

Every irreducible representation belongs to a cuspidal series and has finite length. Choose a lift of the longest representative and apply `rationalAubertFaceApp_surjective` on that support. This gives `rationalAubertFace_exists`, the existence of a surjection from the source to the target for every irreducible.

Assume `RationalAubertExactStatement`. Comparing the Aubert functor with the identity on irreducibles gives preservation of composition length on finite-length objects by `imageLength_eq_of_irreducibles`. Both Jacquet functors preserve finite length and short exact sequences. For exactness, use compact subgroup containment for the standard unipotent radical and for the dynamic contraction group of the inverse cocharacter. Pullback along the Levi homeomorphism preserves these properties, so the two composites are exact on finite-length objects.

Assume in addition that the two composites have equal image lengths on every irreducible. On each finite-length object in a fixed support category the standard restriction of its Aubert dual has finite length. The surjective face comparison is therefore invertible by `isoOfLengthComparison`. The resulting `rationalAubertFaceIso` has the original comparison as its forward map.
