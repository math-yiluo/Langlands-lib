# The map to a linked pair's union and intersection

`linkedSegmentSocleReverseProductQuotientHom_of` constructs the map of
Zelevinsky's Proposition 4.6 using the opposite-endpoints, segment-socle
existence, divisible-block Jacquet and identity-cell quotient statements.
It splits on the optional intersection in the target datum.

In the empty case, the target list has just the union \(U\), so its
degree is the ambient degree. The proof chooses a socle of \(U\), applies
`exists_surjection_to_juxtaposed_union`, and transports the surjection to
the supplied target. This transport uses `SegmentProductOrderedAssembly.singletonIso`
and `SegmentProductDatum.nonempty_iso_of_ofFn_segments_eq`. Surjectivity
and `segmentSocleProduct_nontrivial` then give nonvanishing.
[The juxtaposed quotient](JuxtaposedDecreasingQuotient.md)

In the nonempty case, `exists_overlap_split` gives the interior cut of
the earlier segment. `exists_ne_zero_of_overlap` then applies the
two-block Jacquet formula to the earlier socle and uses the identity-cell
quotient and first adjointness to obtain the map to the supplied product.
[The overlap cut](LinkedSegmentOverlapSplit.md),
[the overlap map](LinkedSegmentOverlapCase.md)
