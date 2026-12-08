# Transport of the integral comparison to the reversed segment data

The comparison in Mœglin–Waldspurger (1989), §I.10, p. 639, uses the fine
operator after restoration of the segment order and reversal inside each
segment. The induction-in-stages description instead gives fine data by
flattening the refinement of the coarse segments.

`IsIntegralComparison` expresses that on one coarse chamber a fine standard
integral admits a coarse standard integral with a commuting square. The
transport lemma eliminates the equality of fine shapes and the heterogeneous
equalities of the block families, permutations and parameter functions. At
each coarse parameter the induced sections are subtypes of scalar functions,
so agreement on these functions identifies the two source maps. After that
identification the target map keeps its compact chart and injectivity, and the
same bound works for the integral comparison.

`exists_segmentQuotientIntegralComparison_of_refinement` uses this transport
with the reversed segment shape, repeated blocks, and reversed parameter
slice.
